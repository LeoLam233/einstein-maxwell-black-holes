"""Resolve Lean import names to tracked source files and make the local proof tree."""
import argparse
import csv
import os
from pathlib import Path
import re
from tempfile import TemporaryDirectory


def module_paths():
    """Map each original Lean path to the single Git source that supplies it."""
    base = Path('src')
    names = Path('verification/modules.txt').read_text(encoding='utf-8').splitlines()
    if len(names) != 12264 or names != sorted(set(names)):
        raise ValueError('Unexpected module inventory')
    files = {}
    for index in sorted(base.rglob('modules.tsv')):
        with index.open(encoding='utf-8', newline='') as table:
            rows = csv.DictReader(table, delimiter='\t')
            if rows.fieldnames != ['module', 'file']:
                raise ValueError(index)
            for row in rows:
                name, leaf = row['module'], row['file']
                if not re.fullmatch(r'\w+(?:\.\w+)*', name, re.ASCII):
                    raise ValueError(name)
                if not re.fullmatch(r'\w{1,85}\.lean', leaf, re.ASCII):
                    raise ValueError(leaf)
                key = 'proof/' + name.replace('.', '/') + '.lean'
                if key in files:
                    raise ValueError(f'Duplicate module {name}')
                files[key] = index.parent / leaf
    if set(files) != {'proof/' + name.replace('.', '/') + '.lean' for name in names}:
        raise ValueError('Source maps and verification/modules.txt disagree')
    if base.is_symlink() or any(p.is_symlink() for p in base.rglob('*')):
        raise ValueError('Symbolic links in src/')
    if (set(files.values()) != set(base.rglob('*.lean')) or
            len({p.as_posix().casefold() for p in files.values()}) != len(names)):
        raise ValueError('Expected exactly one distinct source file per module')
    return files


def check_links(files):
    for logical, tracked in files.items():
        if not tracked.samefile(logical):
            raise ValueError(f'{logical} does not refer to {tracked}. '
                             'Move the generated proof/ directory aside and rerun prepare.py.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--find', metavar='MODULE', help='print the tracked path of a Lean module')
    args = parser.parse_args()
    files = module_paths()
    if args.find:
        key = 'proof/' + args.find.replace('.', '/') + '.lean'
        if key not in files:
            parser.error(f'Unknown project module {args.find}')
        print(files[key].as_posix())
        return
    proof = Path('proof')
    if proof.is_symlink():
        raise ValueError('Unexpected symbolic link at proof/')
    if not proof.exists():
        # Build out of the way so an interruption cannot leave a partial import tree.
        with TemporaryDirectory(dir='.') as tmp:
            for logical, tracked in files.items():
                target = Path(tmp, logical)
                target.parent.mkdir(parents=True, exist_ok=True)
                os.link(tracked, target)
            Path(tmp, 'proof').rename(proof)
    check_links(files)
    print(f'{len(files):,} Lean module paths linked to tracked sources')


if __name__ == '__main__':
    main()
