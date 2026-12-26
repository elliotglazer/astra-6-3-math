"""Build the combined working manuscript from the three accompanying notes."""
from pathlib import Path
import re

folder = Path(__file__).resolve().parent
head = r"""\documentclass[11pt]{article}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb,amsthm}
\usepackage{microtype}
\usepackage[hidelinks]{hyperref}
\newtheorem{theorem}{Theorem}
\setlength{\emergencystretch}{2em}
\title{Covering simultaneous requests\\with bounded visibility}
\author{}
\date{Working manuscript}
\begin{document}
\maketitle
\begin{abstract}
We study a finite covering problem in which each actor observes a prescribed
family of resource states and names a resource outside that family. A state
can cover only a fixed positive fraction of the actors. If the number of
viewers per resource is bounded and any three actors jointly observe at
most one resource, the proportion of
uncovered applicants at resources of bounded load can be made arbitrarily
small. The proof combines auxiliary requests, a transfer argument for
vectors of scores, and an estimate for the coefficients of a polynomial.
\end{abstract}
\section{The covering problem}
\begin{theorem}
Fix \(0<\alpha<1\) and integers \(L\ge1,\ k\ge3\).
Let \(\mathcal T\) be a family of subsets of \([d]\) of size at most
\(k\), with each triple of distinct vertices contained in at most one
member. For each \(T\in\mathcal T\) there is a variable
\(b_T\subseteq[d]\) of size at most \(\lfloor\alpha d\rfloor\).
Actor \(i\) sees the variables with \(i\in T\) and names one resource
\(Y_i\in\mathcal T\) with \(i\notin Y_i\), by any deterministic rule
on its observations.
Put \(A_T=\{i:Y_i=T\}\). Some assignment satisfies
\[
             \sum_{T:\,|A_T|\le L}|A_T\setminus b_T|=o(d)
\]
uniformly in the rules. More generally, for any choice of at most \(L\)
counted applicants at each resource, even after the requests are known,
one assignment leaves only \(o(d)\) of these applicants uncovered.
\end{theorem}

For the last assertion apply the first with a larger fixed load cutoff
\(L'\). At most \(d/L'\) resources have more than \(L'\) applicants,
contributing at most \(Ld/L'\) counted misses. Let \(L'\) tend to infinity
after \(d\). The theorem includes the full family of sets of size at most
three. For larger \(k\) the hypothesis on triples is a restriction.

We will repeatedly use the following form of H\"older's inequality.
Suppose each independent coordinate is used in at most \(r\) members of
a family of random variables \(F_i\). Then
\[
      \mathbb E\prod_i|F_i|\le\prod_i(\mathbb E|F_i|^r)^{1/r}.
\]
Integrate one coordinate at a time, applying H\"older to the at most
\(r\) dependent factors. Call this the read-\(r\) bound. It also bounds
joint exponential moments of sums by taking exponential factors.

Our strategy gives each potential request an independent score. The sum
of products of these scores detects the number of misses through a zero
at one. Section~2 estimates the contribution of requests which remain
unlikely even after revealing the data common to an applicant and one
target viewer. More predictable requests are covered by an additional
system of proposals. The associated positive weights have the product
structure needed for the transfer of Section~3. Section~4 supplies the
construction and completes the proof.
"""


def prettify(text):
    text = re.sub(r"\[([^\]]+)\]\(anti_dichotomy_[^)]+\.md\)", r"\1", text)
    text = re.sub(r"\*\*([^*]+)\*\*", r"\\emph{\1}", text)
    changes = {
        "; the same holds": ". The same holds",
        "; use a zero multiplier": ". Use a zero multiplier",
        "; the other sources": ". The other sources",
        "; for the change": ". For the change",
        "; the remainder": ". The remainder",
        "; it is an auxiliary bit": ". It is an auxiliary bit",
        "; use \\(M_i\\)": ". Use \\(M_i\\)",
        "No adaptivity issue arises: for every fixed choice of added indices this is a pointwise conditional probability bound.": "This pointwise conditional probability bound holds for every choice of added indices, so it applies to adaptive choices as well.",
        "these coordinates: for the hidden score this follows": "these coordinates. For the hidden score this follows",
        r"D_{j,\ell}\): every coordinate": r"D_{j,\ell}\) because every coordinate",
        "the signed total as a local multiplier": "the total absolute mass times the sign of the sampled coefficient as a local multiplier",
        "the independent centered bit of the null-support target": "the independent centered bit of any target avoiding the set",
        "Each removed factor and its copies costs": "All removed factors and their copies cost",
        "In a version with unbounded factors this can be done first for uniformly clipped factors, or by Hölder on the conditional cost factors, as detailed below.": "For unbounded factors the conditional moment estimate is given below.",
        r"(1) of the primary score estimate": r"(P1) of the primary score estimate",
    }
    for before, after in changes.items():
        text = text.replace(before, after)
    return text


def section(key, title):
    text = (folder / ("anti_dichotomy_" + key + ".md")).read_text(encoding="utf-8")
    text = text.split("\n\n", 2)[2]
    if key == "primary":
        text = text.replace("(1)", "(P1)").replace("(2)", "(P2)")
        text = text.replace(r"\tag{1}", r"\tag{P1}").replace(r"\tag{2}", r"\tag{P2}")
    lines = [r"\section{" + title + "}"]
    bullet = False
    for raw in text.splitlines():
        if raw.startswith("* "):
            if not bullet:
                lines.append(r"\begin{itemize}")
                bullet = True
            lines.append(r"\item " + raw[2:])
        else:
            if bullet:
                lines.append(r"\end{itemize}")
                bullet = False
            if raw.startswith("## "):
                raw = r"\subsection{" + raw[3:] + "}"
            lines.append(raw)
    return prettify("\n".join(lines)) + "\n"


body = head
body += section("primary", "Primary scores with local exceptions")
body += section("transfer", "Transferring vectors of scores")
body += section("three", "Construction under the hypothesis on triples")
body += "\\end{document}\n"
(folder / "anti_dichotomy.tex").write_text(body, encoding="utf-8")
