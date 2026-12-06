"""Merge only independently replayed exact-mask results into a checkpoint."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from run_round import case_name, replay


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def records(path):
    with path.open() as stream:
        for line in stream:
            if line.endswith('\n'):
                yield json.loads(line)


def tags(path):
    with path.open('rb') as stream:
        next(stream)
        next(stream)
        return Counter(line.split(maxsplit=1)[0].decode() for line in stream)


def required_checker(counts):
    for tag, checker in [('G', 'packing'), ('L', 'quota'), ('M', 'rank'), ('A', 'recolor')]:
        if counts[tag]:
            return checker
    return 'original'


def archive(options):
    baseline = set(json.loads(options.baseline.read_text()))
    attempts, selected = [], {}

    def add(row, source):
        mask = row['mask']
        if mask not in baseline:
            raise ValueError(f'Unexpected verified mask {mask}')
        counts = tags(source)
        checker = required_checker(counts)
        if digest(source) != row['sha256']:
            raise ValueError(f'Certificate digest mismatch for {source}')
        key = (('original', 'recolor', 'rank', 'quota', 'packing').index(checker), row['nodes'])
        if mask not in selected or key < selected[mask][0]:
            selected[mask] = (key, source, dict(row, checker=checker, leaf_tags={
                tag: counts[tag] for tag in ('A', 'M', 'L', 'G') if counts[tag]
            }))

    for run in options.runs:
        for row in records(run / 'attempts.jsonl'):
            attempts.append(row)
            if row['status'] == 'verified':
                add(row, run / 'certificates' / f'{case_name(row["mask"])}.txt')

    extra = [(path, 'imported-recolor') for path in options.imports]
    extra.extend((path, 'grafted-frontier') for path in options.grafts)
    for path, stage in extra:
        mask = int(path.name.split(':')[0])
        nodes = replay(options.extended, path, mask, options.timeout)
        add({'mask': mask, 'stage': stage, 'nodes': nodes, 'sha256': digest(path)}, path)

    def original_check(item):
        mask, (_, source, row) = item
        if row['checker'] == 'original':
            if replay(options.original, source, mask, options.timeout) != row['nodes']:
                raise ValueError(f'Original verifier node disagreement for {source}')
        return mask, source, row

    with ThreadPoolExecutor(max_workers=options.workers) as pool:
        checked = list(pool.map(original_check, sorted(selected.items())))
    original = {mask for mask, _, row in checked if row['checker'] == 'original'}

    def write(name, content):
        file = options.output / name
        tmp = file.with_suffix('.tmp')
        tmp.write_text(content)
        tmp.replace(file)

    certs = options.output / 'certificates'
    certs.mkdir(parents=True, exist_ok=True)
    rows = []
    for mask, source, row in checked:
        relative = Path('certificates') / f'{case_name(mask)}.txt'
        tmp = (options.output / relative).with_suffix('.tmp')
        shutil.copyfile(source, tmp)
        tmp.replace(options.output / relative)
        rows.append(dict(row, path=str(relative)))
    for name, value in [('verified_new', rows), ('unresolved', sorted(baseline-selected.keys())),
                        ('unresolved_original', sorted(baseline-original))]:
        write(f'{name}.json', json.dumps(value, indent=2) + '\n')
    write('attempts.jsonl', ''.join(json.dumps(row, separators=(',', ':'))+'\n' for row in attempts))
    print(f'{len(selected)} additional exclusions, {len(original)} with the original verifier')
    print(f'{len(baseline-selected.keys())} open with extensions, {len(baseline-original)} on the original ledger')
    print(dict(Counter(row['checker'] for row in rows)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('baseline', type=Path)
    parser.add_argument('original', type=Path)
    parser.add_argument('extended', type=Path)
    parser.add_argument('runs', type=Path, nargs='+')
    parser.add_argument('--import', dest='imports', type=Path, action='append', default=[])
    parser.add_argument('--graft', dest='grafts', type=Path, action='append', default=[])
    parser.add_argument('--timeout', type=float, default=800)
    parser.add_argument('--workers', type=int, default=2)
    archive(parser.parse_args())


if __name__ == '__main__':
    main()
