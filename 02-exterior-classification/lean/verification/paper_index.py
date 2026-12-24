"""Verify the paper index against source and, when supplied, fresh kernel records."""
from collections import deque
import argparse
import csv
import gzip
import hashlib
from pathlib import Path
from graph import Graph
from prepare import module_paths

INDEX = Path('verification/paper-index.tsv')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def table(file):
    opener = gzip.open if file.suffix == '.gz' else open
    with opener(file, 'rt', encoding='utf-8') as data:
        yield from csv.DictReader(data, delimiter='\t', quoting=csv.QUOTE_NONE)


def verify_files(entries):
    assert len(entries) == len({r['name'] for r in entries}) == 321
    assert {r['section'] for r in entries} == {str(k) for k in range(1, 20)} | {'A'}
    sources = module_paths()
    supplements = {p.as_posix(): p for p in Path('verification/checks').glob('*.lean')}
    assert len(supplements) == 15
    sources.update(supplements)
    for r in entries:
        src = sources[r['source']]
        assert src.as_posix() == r['path'], src
        assert src.is_file() and src.suffix == '.lean', src
        raw = src.read_bytes()
        assert hashlib.sha256(raw).hexdigest() == r['sha256'], src
        line = raw.decode('utf-8').splitlines()[int(r['line']) - 1]
        assert r['name'].split('.')[-1] in line, (src, r['line'], r['name'])
        assert set(filter(None, r['axioms'].split(','))) <= ALLOWED
    assert set(supplements) <= {r['source'] for r in entries}
    print('Paper index entries', len(entries))


def bodies(g, root):
    seen = {root}
    queue = deque([root])
    while queue:
        for child in g.pf[queue.popleft()]:
            if child not in seen:
                seen.add(child)
                queue.append(child)
    return seen


def annotations(records, wanted):
    extra = records / 'obligations'
    g = Graph(extra / 'expanded-graph.tsv.gz')
    targets = dict(row.split('\t') for row in Path('verification/targets.tsv').read_text().splitlines())
    assert {g.names[k] for k,v in enumerate(g.kind) if v == 'axiom'} == ALLOWED
    marks = {name: {} for name in wanted}
    for tag in ('P', 'T'):
        root = g.idx[targets[tag]]
        reachable = g.walk(root)
        body = bodies(g, root)
        for name in wanted:
            index = g.idx[name]
            marks[name][tag] = ('root' if index == root else 'body' if index in body
                                else 'mixed' if index in reachable else 'outside')
    checked = {r['name']: r['axioms'] for r in table(records / 'verified-axioms.tsv.gz') if r['name'] in wanted}
    for r in table(extra / 'expanded-axioms.tsv.gz'):
        name = r['name']
        if name not in marks:
            continue
        k = g.idx[name]
        assert k in g.proj and g.flag[k] == 'safe' and r['module'] == g.mod[k]
        source = 'proof/' + r['module'].replace('.', '/') + '.lean'
        if name not in checked:
            source = 'verification/checks/' + r['module'] + '.lean'
        marks[name].update(source=source, line=r['selectionLine'], kind=g.kind[k],
                           axioms=checked.get(name, r['axioms']))
    strict = set()
    for r in table(records / 'independent/extended.tsv.gz'):
        if r['name'] in marks:
            assert r['project'] == 'true' and (r['theorem'] == 'true') == (marks[r['name']]['kind'] == 'thm')
            strict.add(r['name'])
    assert strict == set(wanted), set(wanted) - strict
    return marks


def main():
    if not __debug__:
        raise RuntimeError('Python assertions must be enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--records', type=Path)
    args = parser.parse_args()
    entries = list(table(INDEX))
    verify_files(entries)
    if args.records:
        marks = annotations(args.records, {r['name'] for r in entries})
        for entry in entries:
            for col, val in marks[entry['name']].items():
                assert entry[col] == val, (entry['name'], col, val, entry[col])
        print('Matched source locations, strict replay, axiom sets and dependency paths for both roots.')


if __name__ == '__main__':
    main()
