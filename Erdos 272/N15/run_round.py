import argparse
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parent
N = 15
POINT_MASK = (1 << N) - 1
APS = {1 << i for i in range(N)}
CORES = []
for k in range(2, N + 1):
    masks = {sum(1 << (a + i*d) for i in range(k)) for d in range(1, N) for a in range(N - (k-1)*d)}
    APS.update(masks)
    if k == 7:
        CORES = sorted(masks)
CORE_MASK = (1 << len(CORES)) - 1


def canonical(mask):
    reflected = [CORES.index(int(f'{core:0{N}b}'[::-1], 2)) for core in CORES]
    return min(mask, sum(1 << j for i, j in enumerate(reflected) if mask >> i & 1))


def pool_sizes(masks):
    signatures = Counter()
    for x in range(1, POINT_MASK + 1):
        if x.bit_count() < 2:
            continue
        covered, incompatible = 0, 0
        for j, core in enumerate(CORES):
            trace = x & core
            if trace == core:
                covered |= 1 << j
            elif trace and trace not in APS:
                incompatible |= 1 << j
        signatures[covered, incompatible] += 1
    return {m: sum(k for (cover, bad), k in signatures.items() if cover & ~m == 0 and bad & m == 0) for m in masks}


def case_name(mask):
    return f'{mask}:{CORE_MASK ^ mask}'


def replay(verifier, certificate, mask, timeout):
    name = case_name(mask)
    with certificate.open() as stream:
        if stream.readline().split() != [str(N), str(mask), '22', '-1', str(CORE_MASK ^ mask)]:
            raise ValueError('Certificate header does not encode the requested exact mask')
    check = subprocess.run([verifier, certificate], text=True, capture_output=True, timeout=timeout)
    if check.returncode != 0:
        raise ValueError(f'Verifier returned {check.returncode}: {check.stderr.strip()}')
    first, total = check.stdout.splitlines()
    stem, nodes = first.split()
    nodes = int(nodes)
    if nodes < 1 or stem != name or total != f'VERIFIED 1 certificates, {nodes} nodes':
        raise ValueError(f'Unexpected verifier output: {check.stdout!r}')
    return nodes


def run_case(mask, pool, args, certificates):
    name = case_name(mask)
    start = time.monotonic()
    generator = next((path for capacity, path in args.compact if pool <= capacity), args.generator)
    result = {'mask': mask, 'pool': pool, 'stage': args.stage, 'node_cap': args.node_cap, 'timeout': args.seconds}
    result['generator'] = generator.name
    saved = certificates / f'{name}.txt'
    try:
        with TemporaryDirectory(prefix=f'{mask}-', dir=certificates.parent) as tmp:
            generated = Path(tmp) / saved.name
            if saved.exists():
                nodes = replay(args.verifier, saved, mask, max(120, 4*args.seconds))
            else:
                command = [generator, str(N), str(args.node_cap), name]
                proc = subprocess.run(command, env={**os.environ, 'CERT_DIR': tmp}, capture_output=True,
                                      text=True, timeout=args.seconds)
                result['generator_log'] = proc.stderr.strip()
                if proc.returncode != 0:
                    raise ValueError(f'Generator returned {proc.returncode}')
                spec, count, advertised, outcome = proc.stdout.strip().split(',')
                if spec != name or int(count) != pool or outcome not in {'excluded', 'cap', 'unresolved'}:
                    raise ValueError(f'Unexpected generator output: {proc.stdout!r}')
                result['nodes'] = int(advertised)
                if outcome != 'excluded':
                    return dict(result, status=outcome, elapsed=round(time.monotonic()-start, 2))
                nodes = replay(args.verifier, generated, mask, max(120, 4*args.seconds))
                if nodes != int(advertised):
                    raise ValueError(f'Generator and verifier disagree about node count: {advertised}, {nodes}')
                generated.replace(saved)
            with saved.open('rb') as data:
                digest = hashlib.file_digest(data, 'sha256').hexdigest()
            result.update(status='verified', nodes=nodes, sha256=digest)
    except subprocess.TimeoutExpired as exc:
        result['status'] = 'timeout' if exc.cmd[0] == generator else 'verifier_timeout'
        if exc.stderr:
            errors = exc.stderr.decode(errors='replace') if isinstance(exc.stderr, bytes) else exc.stderr
            result['timeout_log'] = errors.strip()
    except (OSError, ValueError) as exc:
        result.update(status='error', detail=str(exc))
    return dict(result, elapsed=round(time.monotonic()-start, 2))


def write_ledger(out, baseline, verified):
    unresolved = sorted(set(baseline) - verified.keys())
    for name, values in [('unresolved', unresolved), ('verified_new', sorted(verified))]:
        temporary = out / f'{name}.tmp'
        temporary.write_text(json.dumps(values, indent=2) + '\n')
        temporary.replace(out / f'{name}.json')
    return unresolved


def main():
    parser = argparse.ArgumentParser(description='Search and replay exact n=15 masks from a checkpoint ledger.')
    parser.add_argument('generator', type=lambda value: Path(value).resolve(strict=True))
    parser.add_argument('verifier', type=lambda value: Path(value).resolve(strict=True))
    parser.add_argument('--baseline', type=Path, default=ROOT / 'round15/unresolved.json')
    parser.add_argument('--output', type=Path)
    parser.add_argument('--compact', nargs=2, metavar=('CAPACITY', 'GENERATOR'), action='append', default=[])
    parser.add_argument('--stage', default='initial')
    parser.add_argument('--limit', type=int)
    parser.add_argument('--max-pool', type=int)
    parser.add_argument('--only-masks', type=Path)
    parser.add_argument('--workers', type=int, default=6)
    parser.add_argument('--seconds', type=float, default=12)
    parser.add_argument('--node-cap', type=int, default=160000)
    args = parser.parse_args()
    if args.workers < 1 or args.seconds <= 0 or args.node_cap < 1 or (args.limit is not None and args.limit < 0):
        parser.error('Worker and search budgets must be positive and a case limit must be nonnegative.')
    try:
        args.compact = sorted((int(capacity), Path(path).resolve(strict=True)) for capacity, path in args.compact)
    except (OSError, ValueError) as error:
        parser.error(f'Invalid compact generator: {error}')
    if any(capacity <= 0 for capacity, _ in args.compact):
        parser.error('Compact generator capacities must be positive.')
    if args.output is None:
        if args.baseline.resolve() != (ROOT / 'round15/unresolved.json').resolve():
            parser.error('Use a separate output directory for a new checkpoint.')
        args.output = ROOT / 'round16'
    if args.output.resolve() == args.baseline.resolve().parent:
        parser.error('The output directory must differ from the baseline directory.')
    baseline = json.loads(args.baseline.read_text())
    universe = {canonical(m) for m in range(CORE_MASK + 1) if m.bit_count() >= 4}
    if len(CORES) != 12 or len(universe) != 1953 or len(set(baseline)) != len(baseline):
        raise ValueError('Checkpoint has duplicate masks or the reflection universe has the wrong size')
    if not set(baseline) <= universe:
        raise ValueError('Checkpoint contains a noncanonical mask')
    requested = set(json.loads(args.only_masks.read_text())) if args.only_masks else set(baseline)
    if not requested <= set(baseline):
        parser.error('Requested masks must belong to the checkpoint.')
    out = args.output.resolve()
    certificates = out / 'certificates'
    certificates.mkdir(parents=True, exist_ok=True)
    with (out / 'attempts.jsonl').open('a+') as stream:
        fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
        stream.seek(0)
        records = [json.loads(line) for line in stream]
        verified = {row['mask']: row for row in records if row['status'] == 'verified'}
        for mask, row in verified.items():
            cert = certificates / f'{case_name(mask)}.txt'
            with cert.open('rb') as data:
                if mask not in baseline or hashlib.file_digest(data, 'sha256').hexdigest() != row['sha256']:
                    raise ValueError(f'Changed or unexpected verified certificate for mask {mask}')
        unresolved = write_ledger(out, baseline, verified)
        attempted = {row['mask'] for row in records if row['stage'] == args.stage}
        pools = pool_sizes(m for m in unresolved if m in requested and m not in attempted)
        eligible = (m for m in pools if args.max_pool is None or pools[m] <= args.max_pool)
        targets = sorted(eligible, key=lambda m: (pools[m], m))[:args.limit]
        print(f'{len(verified)} verified so far, {len(unresolved)} unresolved, {len(targets)} queued', flush=True)
        with ThreadPoolExecutor(max_workers=args.workers) as workers:
            queue = iter(targets[args.workers:])
            jobs = {workers.submit(run_case, mask, pools[mask], args, certificates)
                    for mask in targets[:args.workers]}
            while jobs:
                completed, jobs = wait(jobs, return_when=FIRST_COMPLETED)
                for job in completed:
                    result = job.result()
                    json.dump(result, stream, separators=(',', ':'))
                    stream.write('\n')
                    stream.flush()
                    if result['status'] == 'verified':
                        verified[result['mask']] = result
                        unresolved = write_ledger(out, baseline, verified)
                    print(f"{result['mask']:4} {result['status']:16} {result['elapsed']:6.2f}s "
                          f"nodes={result.get('nodes', '-')} remaining={len(unresolved)}", flush=True)
                    mask = next(queue, None)
                    if mask is not None:
                        jobs.add(workers.submit(run_case, mask, pools[mask], args, certificates))
        print(f'{len(verified)} exclusions verified, {len(unresolved)} unresolved', flush=True)


if __name__ == '__main__':
    main()
