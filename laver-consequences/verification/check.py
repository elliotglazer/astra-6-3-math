"""Reproduce the Laver project from its checked-in sources."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
STEM = 'laver-consequences'
TEX = ROOT / 'manuscript' / (STEM + '.tex')
PDF = TEX.with_suffix('.pdf')
MANIFEST = ROOT / 'SHA256SUMS'


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(args, cwd):
    result = subprocess.run(args, cwd=cwd, env={**os.environ, 'TZ': 'UTC'},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(result.returncode == 0, result.stdout.decode(errors='replace'))
    return result.stdout


def manifest():
    entries = []
    for path in sorted(ROOT.rglob('*')):
        if '.lake' in path.parts or path == MANIFEST or not path.is_file():
            continue
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        entries.append(f'{digest}  {path.relative_to(ROOT)}\n')
    return ''.join(entries)


def references():
    for page in ROOT.rglob('*.md'):
        if '.lake' in page.parts:
            continue
        for link in re.findall(r'\]\(([^)]+)\)', page.read_text()):
            if not link.startswith('https://'):
                target = (page.parent / link.split('#')[0]).resolve()
                require(target.is_relative_to(ROOT) and target.is_file(), f'Broken link {link}')
    source = TEX.read_text()
    labels = re.findall(r'\\label\{([^}]+)\}', source)
    refs = re.findall(r'\\(?:eq)?ref\{([^}]+)\}', source)
    require(len(labels) == len(set(labels)) and set(refs) <= set(labels), 'Check TeX labels')
    keys = re.findall(r'\\bibitem\{([^}]+)\}', source)
    cites = re.findall(r'\\cite(?:\[[^]]*\])?\{([^}]+)\}', source)
    require(len(keys) == len(set(keys)) and set(keys) == {k for c in cites for k in c.split(',')},
            'Check bibliography')


def proof_map():
    """Check the paper numbering and the source and Lean links in the proof map."""
    page = ROOT / 'verification/PROOF-MAP.md'
    guide = page.read_text()
    require(hashlib.sha256(TEX.read_bytes()).hexdigest() in guide, 'Stale proof map')
    starts = [i for i, line in enumerate(TEX.read_text().splitlines(), 1)
              if re.match(r'^\\begin\{(?:theorem|lemma|corollary|proposition|definition)\}', line)]
    rows = [line for line in guide.splitlines() if re.match(r'^\| \d+ \|', line)]
    require(len(rows) == len(starts) == 22, 'Incomplete proof map')
    for number, (line, start) in enumerate(zip(rows, starts), 1):
        require(line.startswith(f'| {number} |') and f'{TEX.name}#L{start})' in line,
                f'Wrong TeX location for result {number}')
        for key, path, pos in re.findall(r'\x60(\w+)\x60\]\(([^)]+\.lean)#L(\d+)\)', line):
            decl = (page.parent / path).read_text().splitlines()[int(pos)-1]
            require(re.search(r'\b' + key + r'\b', decl), f'Stale Lean link for {key}')


def rebuild(work):
    shutil.copyfile(TEX, work / TEX.name)
    for _ in range(3):
        run(['pdflatex', '-no-shell-escape', '-halt-on-error', '-interaction=nonstopmode',
             TEX.name], work)
    log = (work / (STEM + '.log')).read_text()
    issues = re.findall('.*(?:Warning:|Overfull|Missing character:).*', log)
    require(not issues, '\n'.join(issues))
    return (work / PDF.name).read_bytes()


def lean(work, replay):
    project = work / 'lean'
    shutil.copytree(ROOT / 'lean', project, ignore=shutil.ignore_patterns('.lake'))
    run(['lake', 'build'], project)
    run(['lake', 'env', 'lean', 'Consequences.lean'], project)
    audit = run(['lake', 'env', 'lean', 'Check.lean'], project)
    require(audit == (ROOT / 'verification/axioms.txt').read_bytes(), 'Lean audit differs')
    lines = audit.decode().splitlines()
    expected = (project / 'Check.lean').read_text().count('#print axioms')
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    require(len(lines) == expected, 'Missing axiom report')
    for line in lines:
        if line.endswith('does not depend on any axioms'):
            continue
        report = re.fullmatch(r"'.+' depends on axioms: \[([^\]]*)\]", line)
        require(report and set(report.group(1).split(', ')) <= allowed,
                f'Unexpected axiom report {line}')
    print(audit.decode(), end='')
    if replay:
        # The 4.36.0 checker can crash on a package prefix. Replay leaf modules separately.
        modules = sorted((project / 'Consequences').glob('*.lean'))
        require(modules, 'No proof modules to replay')
        for module in modules:
            name = 'Consequences.' + module.stem
            run(['lake', 'env', 'leanchecker', name], project)
            print(f'Kernel replay passed for {name}.')



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuild', action='store_true', help='compare clean TeX build')
    parser.add_argument('--lean', action='store_true', help='build and audit in a fresh directory')
    parser.add_argument('--replay', action='store_true',
                        help='also replay each proof module in the Lean kernel (implies --lean)')
    args = parser.parse_args()
    require(manifest() == MANIFEST.read_text(), 'Manifest mismatch')
    references()
    proof_map()
    output = run([sys.executable, 'low_rows.py'], ROOT / 'verification')
    require(output == (ROOT / 'verification/low_rows.txt').read_bytes(), 'Low-row check differs')
    print(output.decode(), end='')
    with tempfile.TemporaryDirectory() as name:
        work = Path(name)
        if args.rebuild:
            require(rebuild(work) == PDF.read_bytes(), 'PDF differs')
            print('Clean PDF rebuild matches.')
        if args.lean or args.replay:
            lean(work, args.replay)
    print('Checks passed.')


if __name__ == '__main__':
    main()
