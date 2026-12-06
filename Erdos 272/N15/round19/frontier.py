"""Checkpoint a mode-22 proof tree as independently searchable branches."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import fcntl
from functools import cache
from itertools import islice
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def patch_env(path, task, depth):
    names = {'CERT_DIR', 'FRONTIER_DIR', 'FRONTIER_DEPTH', 'RESUME_TASK'}
    env = {k: v for k, v in os.environ.items() if k not in names}
    env['CERT_DIR'] = str(path)
    if depth is not None:
        env.update(FRONTIER_DIR=str(path), FRONTIER_DEPTH=str(depth))
    if (task / 'input.state').exists():
        env['RESUME_TASK'] = str(task / 'input.state')
    return env


def header_and_remainder(cert):
    with cert.open('rb') as f:
        return f.readline(), f.readline(), f.read()


def task_depth(task):
    s = task / 'input.state'
    if not s.exists():
        return 0
    with s.open() as stream:
        fingerprint, v, x, h = stream.read().splitlines()
    return int(h.split()[0])


def search(task, options, split):
    name = f'{options.mask}:{4095 ^ options.mask}'
    with TemporaryDirectory(dir=task, prefix='attempt-') as tmp:
        tmp = Path(tmp)
        depth = task_depth(task) + 1 if split else None
        command = [options.generator, '15', str(options.node_cap), name]
        try:
            proc = subprocess.run(command, env=patch_env(tmp, task, depth), timeout=options.seconds,
                                  capture_output=True, text=True)
        except subprocess.TimeoutExpired:
            return 'timeout', None
        if proc.returncode:
            raise RuntimeError(f'{task}: generator exited {proc.returncode}: {proc.stderr}')
        spec, _, nodes, status = proc.stdout.strip().split(',')
        if spec != name or status not in ('cap', 'unresolved', 'excluded', 'frontier'):
            raise ValueError(f'{task}: unexpected generator result {proc.stdout!r}')
        nodes = int(nodes)
        if status in ('cap', 'unresolved'):
            return status, nodes
        source = tmp / f'{name}.txt'
        h, order, tree = header_and_remainder(source)
        if h.split() != [b'15', str(options.mask).encode(), b'22', b'-1',
                         str(4095 ^ options.mask).encode()] or not order or not tree:
            raise ValueError(f'{task}: invalid fragment')
        holes = [int(s.split()[1]) for s in tree.splitlines() if s.startswith(b'? ')]
        if set(holes) != set(range(len(holes))) or bool(holes) != (status == 'frontier'):
            raise ValueError(f'{task}: invalid branch indices')
        for i in holes:
            child = task / f'{i:04}'
            child.mkdir(exist_ok=True)
            (tmp / f'{i}.state').replace(child / 'input.state')
        source.replace(task / 'fragment.txt')
        return status, nodes


def effort(task, options):
    status, nodes = search(task, options, split=False)
    first = status, nodes
    if status in ('cap', 'timeout') and task_depth(task) < options.max_depth:
        status, nodes = search(task, options, split=True)
        return [first, (status, nodes)]
    return [first]


@cache
def holes_in(fragment):
    with fragment.open('rb') as f:
        next(f)
        next(f)
        return tuple(int(line.split()[1]) for line in f if line.startswith(b'? '))


def pending(task):
    fragment = task / 'fragment.txt'
    if not fragment.exists():
        yield task
        return
    for index in holes_in(fragment):
        yield from pending(task / f'{index:04}')


def graft(task, output, header):
    h, order, body = header_and_remainder(task / 'fragment.txt')
    if (h, order) != header:
        raise ValueError(f'{task}: fragment vertex order differs')
    for line in body.splitlines(keepends=True):
        if line.startswith(b'? '):
            graft(task / f'{int(line.split()[1]):04}', output, header)
        else:
            output.write(line)


def run(options):
    workspace = options.output / str(options.mask)
    workspace.mkdir(exist_ok=True, parents=True)
    with (workspace / 'run.lock').open('w') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        root = workspace / 'root'
        root.mkdir(exist_ok=True)
        name = f'{options.mask}:{4095 ^ options.mask}'
        result = workspace / f'{name}.txt'
        with (workspace / 'attempts.jsonl').open('a') as log:
            def record(task, attempts):
                for status, nodes in attempts:
                    entry = {'branch': str(task.relative_to(workspace)), 'depth': task_depth(task),
                             'status': status, 'nodes': nodes, 'seconds': options.seconds,
                             'node_cap': options.node_cap}
                    log.write(json.dumps(entry, separators=(',', ':')) + '\n')
                    log.flush()
                    print(entry, flush=True)

            if not (root / 'fragment.txt').exists():
                record(root, [search(root, options, split=True)])
                if not (root / 'fragment.txt').exists():
                    raise RuntimeError('Could not split the root')
            seen = set()
            with ThreadPoolExecutor(max_workers=options.workers) as workers:
                jobs = {}
                while True:
                    slots = min(options.workers-len(jobs), options.task_limit-len(seen)-len(jobs))
                    scheduled = set(jobs.values())
                    todo = (t for t in pending(root) if t not in seen and t not in scheduled)
                    for task in islice(todo, slots):
                        jobs[workers.submit(effort, task, options)] = task
                    if not jobs:
                        break
                    done, _ = wait(jobs, return_when=FIRST_COMPLETED)
                    for job in done:
                        t = jobs.pop(job)
                        record(t, job.result())
                        seen.add(t)

        unfinished = list(pending(root))
        if unfinished:
            print(f'{len(unfinished)} pending branch tasks', flush=True)
            return
        staged = workspace / 'candidate.tmp'
        h, order, _ = header_and_remainder(root / 'fragment.txt')
        with staged.open('wb') as stream:
            stream.write(h)
            stream.write(order)
            graft(root, stream, (h, order))
        # The verifier reports the input filename as the case identifier.
        with TemporaryDirectory(dir=workspace, prefix='replay-') as tmp:
            candidate = Path(tmp) / result.name
            staged.replace(candidate)
            replay = subprocess.run([options.verifier, candidate], capture_output=True, text=True,
                                    timeout=options.replay_timeout)
            if replay.returncode:
                raise RuntimeError(f'Grafted tree with {len(order.split())} candidates failed replay: '
                                   f'{replay.stderr.strip()}')
            first, summary = replay.stdout.splitlines()
            case, count = first.split()
            if case != name or int(count) <= 0 or summary != f'VERIFIED 1 certificates, {count} nodes':
                raise ValueError(f'Unexpected verifier output: {replay.stdout!r}')
            candidate.replace(result)
            print(summary, flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('mask', type=int)
    p.add_argument('generator', type=lambda x: Path(x).resolve(strict=True))
    p.add_argument('verifier', type=lambda x: Path(x).resolve(strict=True))
    p.add_argument('output', type=lambda x: Path(x).resolve())
    p.add_argument('--workers', type=int, default=2)
    p.add_argument('--seconds', type=float, default=30)
    p.add_argument('--node-cap', type=int, default=80000)
    p.add_argument('--task-limit', type=int, default=24)
    p.add_argument('--max-depth', type=int, default=5)
    p.add_argument('--replay-timeout', type=float, default=800)
    a = p.parse_args()
    if not (0 < a.mask < 4096 and a.mask.bit_count() >= 4):
        p.error('Expected a 12-bit mask with at least four covered cores')
    if min(a.workers, a.seconds, a.node_cap, a.task_limit, a.max_depth, a.replay_timeout) <= 0:
        p.error('Budgets and depth must be positive')
    run(a)


if __name__ == '__main__':
    main()
