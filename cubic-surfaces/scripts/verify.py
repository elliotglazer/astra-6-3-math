"""Check the release files. This script never fetches a URL or executes a notebook."""

from collections import Counter
import csv
import posixpath
from hashlib import sha256
from pathlib import Path
import re
import sys
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
SUMS = ROOT / "SHA256SUMS"
DIGEST = re.compile("[a-f0-9]{64}")
READING = "9db67b13a45891d593caaad6cb92d6932e1777f474334833770f4eee99a31e7a"
INTERFACES = "b6e97998924b554ed69f6d3f9883384ed989e177dad0d63dea098a87bff3241f"
ARTICLE = "1e5f0a23353025f14822ee08a829e022d9b6d61bbafa39c68eaec716d6a2d0fb"
EXTRACT = "a71db0ace9d2f6b0b28287ffeb9b1e474bf1a165fa529cd5bf490f170fa72c5a"
FAMILY = "5672e13c59fd780bc06238e4318f7569722b5dd6b033812744301e53720dfa54"
LINK = re.compile(r"\[[^\]\n]*?\]\(([^)\n]+)\)")
TEX = "manuscript/cubic-surfaces.tex"
PDF = "manuscript/cubic-surfaces.pdf"


def check(test, *what):
    if not test:
        raise ValueError(" ".join(map(str, what)))


def read(name):
    return (ROOT / name).read_text(encoding="utf-8-sig")


def digest(name):
    return sha256((ROOT / name).read_bytes()).hexdigest()


def manifest():
    actual = set()
    for p in ROOT.rglob("*"):
        check(not p.is_symlink(), "symlink", p)
        if p.is_file() and p != SUMS:
            actual.add(p.relative_to(ROOT).as_posix())
    declared = {}
    for line in read("SHA256SUMS").splitlines():
        h, name = line.split("  ", 1)
        check(DIGEST.fullmatch(h) and name not in declared, "manifest", name)
        declared[name] = h
    check(actual == declared.keys(), "missing or extra files", actual ^ declared.keys())
    for name in sorted(actual):
        check(digest(name) == declared[name], "checksum", name)
    print("Project files verified:", len(actual))
    return actual


def origins(names):
    rows = list(csv.DictReader(read("research/ORIGINS.tsv").splitlines(), delimiter="\t"))
    expected = {n for n in names if n.startswith(("research/", "verification/sources/"))}
    expected.difference_update({"research/ORIGINS.tsv", "research/INDEX.md"})
    check(len(rows) == len(expected) == 291, "origin count")
    seen = set()
    for row in rows:
        name = row["path"]
        check(name in expected and name not in seen, "origin path", name)
        seen.add(name)
        check(row["form"] in ("math", "extract", "links", "exact"), "form", name)
        check(DIGEST.fullmatch(row["input_sha256"]), "input digest", name)
        check(digest(name) == row["published_sha256"], "edition", name)
        if row["form"] == "exact":
            check(row["input_sha256"] == row["published_sha256"], "exact", name)
        check(row["input_basename"] and row["input_lines"], "provenance", name)
    check(digest("research/drafts/family-proof.md") == FAMILY, "surface reading")
    copy = "research/second-reading/cubics-for-review.tex"
    check(digest(copy) == READING, "second reading")
    reports = sorted(n for n in names if n.startswith("research/second-reading/")
                     and n.endswith(".md"))
    check(len(reports) == 20, "second-reading count")
    for i, name in enumerate(reports, 1):
        check(Path(name).name.startswith(f"{i:02d}-"), "reader ID", name)
        check(READING in read(name).lower(), "reading copy", name)
        check("../" + name in read("verification/FINDINGS.md"), "unlinked report", name)
    print("Origin records:", len(rows), dict(sorted(Counter(r["form"] for r in rows).items())))
    print("Second-reading reports:", len(reports))
    copy = "research/interface-checks/cubics-interface-copy.tex"
    check(digest(copy) == INTERFACES, "cross-check copy")
    reports = sorted(n for n in names if n.startswith("research/interface-checks/")
                     and n.endswith(".md"))
    check(len(reports) == 20, "cross-check count")
    for i, name in enumerate(reports, 1):
        check(Path(name).name.startswith(f"{i:02d}-"), "reader ID", name)
        check(INTERFACES in read(name).lower(), "reading copy", name)
        check("../" + name in read("verification/FINDINGS.md"), "unlinked report", name)
    print("Cross-check reports:", len(reports))
    check(digest("research/article-reading/assembly-body.tex") == EXTRACT, "proof extract")
    check(digest("research/article-reading/cubics-article-copy.tex") == ARTICLE, "article copy")
    findings = read("verification/FINDINGS.md")
    checks = re.findall(r"^\| (J[0-9]{2}) \|", findings, re.M)
    check(checks == [f"J{i:02d}" for i in range(1, 21)], "article reading IDs")
    print("Article reading summaries:", len(checks))


def headers(text):
    ids = set(re.findall(r'<a\s+(?:id|name)="([^"]+)"', text))
    for title in re.findall(r"^#{1,6}\s+(.+)$", text, re.M):
        title = LINK.sub(lambda m: m[0].split("](")[0][1:], title)
        key = re.sub(r"[^\w -]", "", title.lower().strip()).replace(" ", "-")
        ids.add(key)
    return ids


def links(names):
    markdown = {n: read(n) for n in names if n.endswith(".md")}
    anchors = {n: headers(t) for n, t in markdown.items()}
    bad, edges = [], 0
    for name, s in sorted(markdown.items()):
        for raw in LINK.findall(s):
            link = urlsplit(raw.strip("<>"))
            if link.scheme in {"https", "http"} and link.netloc:
                continue
            check(not link.scheme and not link.netloc, "unexpected link", name, raw)
            # Skip formulae such as the adjacent delimiters in E[3](K).
            if link.path and "." not in link.path and "/" not in link.path:
                if link.path != "SHA256SUMS":
                    continue
            if "\\" in link.path:
                continue
            local = name
            if link.path:
                local = posixpath.normpath(
                    posixpath.join(posixpath.dirname(name), unquote(link.path)))
            fragment = unquote(link.fragment)
            if local not in names | {"SHA256SUMS"}:
                bad.append((name, raw))
            elif fragment and not re.fullmatch(r"L\d+(-L\d+)?", fragment):
                if fragment not in anchors.get(local, set()):
                    bad.append((name, raw))
            edges += 1
    check(not bad, "relative links", bad)
    print("Internal Markdown references checked:", edges)


def inventory(names):
    records = sorted(n for n in names if n.startswith("verification/sources/"))
    sig = r"^#{2,4} ([A-Z]{2,3}-\d+[a-z]?)(?:\b|$)"
    ids = [x for name in records for x in re.findall(sig, read(name), re.M)]
    check(len(records) == 19 and len(ids) == len(set(ids)) == 228, "source register")
    tex = read(TEX)
    check(r"\author{GPT-6.3 Astra}" in tex and r"\record{" not in tex, "article")
    check(tex.startswith(r"\documentclass[11pt,reqno,a4paper]{amsart}"), "article class")
    bib = re.findall(r"\\bibitem\{([^}]+)\}", tex)
    cites = re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", tex)
    used = {key.strip() for group in cites for key in group.split(",")}
    check(len(bib) == len(set(bib)) == 26 and used == set(bib), "citations", used ^ set(bib))
    labels = re.findall(r"\\label\{([^}]+)\}", tex)
    refs = set(re.findall(r"\\(?:eqref|ref|pageref|autoref)\{([^}]+)\}", tex))
    check(len(labels) == len(set(labels)) and refs <= set(labels), "labels", refs - set(labels))
    tags = re.findall(r"\\tag\{([^}]+)\}", tex)
    check(tags == [str(i) for i in range(1, 40)], "numbered displays")
    print("Bibliography, labels and display tags:", len(bib), len(labels), len(tags))
    for n in records:
        check(n.removeprefix("verification/") in read("verification/SOURCES.md"), n)
    claims = re.findall(r"^\*\*([A-Z]+\d+) ·", read("verification/CLAIMS.md"), re.M)
    check(len(claims) == len(set(claims)) == 62, "claim register")
    print("Application entries:", len(ids), "in", len(records), "files")
    print("Grouped internal proof entries:", len(claims))
    pdf = (ROOT / PDF).read_bytes()
    check(pdf.startswith(b"%PDF-") and pdf.rstrip().endswith(b"%%EOF"), "PDF container")
    for name in (TEX, PDF):
        check(digest(name) in read("verification/RELEASE.md"), "release digest", name)
    for h in (READING, INTERFACES, ARTICLE):
        check(h in read("verification/FINDINGS.md"), "reading digest")
    print("Manuscript hashes agree with release record.")


def main():
    check(sys.version_info >= (3, 9), "Python 3.9 or newer required")
    names = manifest()
    origins(names)
    links(names)
    inventory(names)


if __name__ == "__main__":
    main()
