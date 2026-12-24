"""Sequence-HOD release integrity, local links and reviewed text identities. Python 3.9+."""
import argparse
import csv
import hashlib
import io
import json
from pathlib import Path
import re
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
SUMS = 'SHA256SUMS'
EXTERNAL = {'0ad98b0e500efe612e36ced89217f4e0f4aeddef09e7171ae32c79bbfd4bfcc9'}
COUNTS = dict(zip('ABDCGEFHJKM', [17, 19, 18, 23, 23, 24, 16, 22, 33, 12, 18]))
COUNTS.update(L=12, ChA=14, ChB=14, ChF=16, ChQ=13, ChG=17, ChD=17, ChH=15, ChE=16, ChS=9, ChU=12, ChML=7, ApA=20, ApB=14, ApC=10, ApD=19, ApE=13, ApG=8, ApH=12,
              ApR=6, ApT=5, ApN=13)


def require(test, msg):
    if not test:
        raise SystemExit(msg)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inventory():
    listed = {}
    for p in ROOT.rglob('*'):
        require(not p.is_symlink(), f'Unexpected symlink {p}')
        if p.is_file() and p != ROOT / SUMS and '__pycache__' not in p.parts:
            listed[p.relative_to(ROOT).as_posix()] = p.read_bytes()
    todo = set(listed)
    for row in (ROOT / SUMS).read_text(encoding='utf8').splitlines():
        code, sep, path = row.partition('  ')
        require(sep and path in todo, f'Missing, repeated or invalid path {path}')
        require(digest(listed[path]) == code, f'Digest mismatch for {path}')
        todo.remove(path)
    require(not todo, f'Unlisted release files {sorted(todo)}')
    return listed


def interval(b, first, last):
    ls = b.splitlines(keepends=True)
    require(1 <= first <= last <= len(ls), 'Invalid line range')
    return b''.join(ls[first-1:last])


def recover(files):
    recipes = json.loads(files['verification/INPUTS.json'])
    texts = {}
    for key, recipe in recipes.items():
        require(re.fullmatch('[A-Za-z0-9-]+(/[A-Za-z0-9-]+)?[.](md|tex|pdf)', key),
                f'Invalid record name {key}')
        if 'file' in recipe:
            b = files[recipe['file']]
        elif 'join' in recipe:
            b = b''.join(texts[i] + b'\n' for i in recipe['join'])
        else:
            parent = texts[recipe['source']]
            if 'lines' in recipe:
                b = interval(parent, *recipe['lines'])
            else:
                old = parent.decode().splitlines(keepends=True)
                parts, offset = [], 0
                for i, j, contents in recipe['edits']:
                    require(offset <= i <= j <= len(old), f'Overlapping edit in {key}')
                    parts.extend(old[offset:i])
                    parts.append(contents)
                    offset = j
                b = (''.join(parts) + ''.join(old[offset:])).encode()
        require(digest(b) == recipe['sha256'], f'Bad reconstruction for {key}')
        texts[key] = b
    return texts


def rows(files, name):
    return csv.reader(io.StringIO(files[name].decode()), delimiter='\t')


def references(files, texts):
    locations = set(map(digest, texts.values()))
    reports = [p for p in files if p.startswith('verification/reviews/')]
    requested = set()
    for path in reports:
        wanted = set(re.findall(r'\b[0-9a-f]{64}\b', files[path].decode()))
        require(wanted and wanted <= locations | EXTERNAL,
                f'Check binding of {path} {wanted - locations - EXTERNAL}')
        requested.update(wanted)
    require(len(reports) == 53 and EXTERNAL <= requested, 'Review set incomplete')
    require(all(h in files['verification/SOURCES.md'].decode() for h in EXTERNAL),
            'Missing external digest')
    print(f'{len(reports)} reports, {len(requested - EXTERNAL)} distinct reconstructed '
          'inputs plus the external scan identifier.')
    sections = rows(files, 'verification/SECTIONS.tsv')
    next(sections)
    parts = []
    claim_text = files['verification/CLAIMS.md'].decode()
    links = re.findall(r'manuscript/sequence-hod[.]tex#L(\d+)-L(\d+)\)', claim_text)
    component_ranges = []
    for label, start, end, code in sections:
        component_ranges.append((start, end))
        chunk = interval(texts['release.tex'], int(start), int(end))
        require(chunk == texts['edition/' + label + '.tex'] and digest(chunk) == code,
                f'Section bounds for {label}')
        parts.append(chunk)
    require(sorted(links) == sorted(component_ranges),
            'Manuscript links do not cover the component intervals once each')
    require(b''.join(part + b'\n' for part in parts) == texts['release.tex'],
            'Incomplete manuscript coverage')
    research = rows(files, 'research/ORIGINS.tsv')
    next(research)
    todo = {Path(p).name for p in files if p.startswith('research/') and p.endswith('.md')}
    for name, status, inp, out in research:
        require(name in todo and status and inp in locations, f'Unknown note input {name}')
        require(digest(files['research/' + name]) == out, f'Note mismatch {name}')
        todo.remove(name)
    require(not todo, f'Missing note records {sorted(todo)}')


def check_links(files):
    count = 0
    for name, data in files.items():
        if not name.endswith('.md'):
            continue
        for url in re.findall(r'\]\(([^)\n]+)\)', data.decode()):
            if url.startswith('https://'):
                continue
            target, _, anchor = unquote(url).partition('#')
            path = ((ROOT / name).parent / target).resolve() if target else ROOT / name
            require(ROOT in path.parents and (path.relative_to(ROOT).as_posix() in files or path == ROOT / SUMS),
                    f'Broken local reference in {name} to {url}')
            if anchor:
                match = re.fullmatch(r'L(\d+)(?:-L(\d+))?', anchor)
                if not match and target.endswith('.md'):
                    heads = re.findall(r'(?m)^#{1,6}\s+(.+)$', path.read_text(encoding='utf8'))
                    ids = {re.sub(r'[^\w -]', '', h.lower()).replace(' ', '-') for h in heads}
                    require(anchor in ids, f'Unknown heading {anchor} in {name} to {target}')
                    count += 1
                    continue
                require(match is not None, f'Unrecognized anchor {url}')
                a, b = match.groups()
                interval(path.read_bytes(), int(a), int(b or a))
            count += 1
    print(f'{count} local Markdown links resolve.')


def content(files):
    tex = files['manuscript/sequence-hod.tex'].decode().split(r'\begin{document}', 1)[1]
    labels = re.findall(r'\\label\{([^}]+)\}', tex)
    labels += re.findall(r'\\partsec\{[^}]*\}\{([^}]+)\}', tex)
    refs = re.findall(r'\\(?:ref|eqref|here|pageref)\{([^}]+)\}', tex)
    refs += re.findall(r'\\hyperref\[([^]]+)\]', tex)
    require(len(labels) == len(set(labels)), 'Repeated TeX label')
    require(set(refs) <= set(labels), f'Undefined TeX labels {set(refs)-set(labels)}')
    require(set(re.findall(r'\\cite(?:\[[^]]*\])?\{([^}]+)\}', tex)) <=
            set(re.findall(r'\\bibitem\{([^}]+)\}', tex)), 'Missing citation key')
    for code, n in COUNTS.items():
        ledger = files[f'research/{code}-ledger.md'].decode()
        actual = re.findall(r'(?m)^(?:\| |## |\*\*)\[?(' + code + r'\d\d)\b', ledger)
        require(actual == [f'{code}{i:02}' for i in range(1, n+1)], f'Check ledger {code} {actual}')
    print(f'{len(labels)} TeX labels, {len(refs)} checked references, '
          f'{sum(COUNTS.values())} claim records.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export', metavar='NEW_DIRECTORY', type=Path,
                        help='also extract individual inputs in a new directory')
    arg = parser.parse_args()
    files = inventory()
    print(f'{len(files)} files match SHA256SUMS.')
    inputs = recover(files)
    print(f'{len(inputs)} records match their individual digests.')
    require(digest(inputs['sequence-100.tex']) ==
            '2b55c58d3ae3740d1e0e872517433bc480d5d1e84c8c75e6badb37650a1c45a7',
            'Wrong predecessor manuscript')
    for key in ('sequence-100.tex', 'release.tex', 'release.pdf'):
        require(digest(inputs[key]).encode() in files['verification/AUTHOR.md'],
                f'Missing author record for {key}')
    references(files, inputs)
    content(files)
    check_links(files)
    if arg.export:
        arg.export.mkdir(exist_ok=False)
        for name, data in inputs.items():
            out = arg.export / name
            out.parent.mkdir(exist_ok=True, parents=True)
            with out.open('xb') as handle:
                handle.write(data)
    print('Integrity checks only. Mathematical verification is documented separately.')
