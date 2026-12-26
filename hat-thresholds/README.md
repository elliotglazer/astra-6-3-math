# Score thresholds for hat guessing on countable stacks

[Paper, 120 pages](manuscript/hat-thresholds.pdf) · [TeX](manuscript/hat-thresholds.tex) · [Research guide](RESEARCH.md) · [Scope](PROJECT.md) · [Release 1.0.0](verification/RELEASE.md)

Each player predicts $h$ bits on their own countable stack after seeing all other stacks. All $h$ predictions must be right for that player to score. How many players does it take to guarantee at least $w$ points?

Assuming the consistency of ZFC, the possible answers $M_h(w)$ for a single pair are

| Guesses per player | Possible least team sizes |
|---|---|
| $h=1$ | $2w$ |
| $h\ge2$ | Every integer from $2w+2$ through $2^h w$ |

At two guesses, any prescribed finite number of extra points can cost just one extra player apiece, in succession. The model can depend on the length. In every one universe of ZFC there is an internal finite bound for each fixed $h$. The distinction persists even if the extensions realizing the runs have the same continuum.

| Where to start | Argument |
|---|---|
| §§1–2 | Individual values, the obstruction for small teams and interpolation by Cohen forcing |
| §3 | Turning a finite improvement into a uniform bound on run length |
| §§4–15 | Constructing a strategy on a larger team |
| §§16–27 | Bounding the effects of all tests by the smaller team |
| §§28–32 | Making both bounds hold in the same extension |
| §33 | Locating the first saving and the run, and fixing the continuum |
| Appendices A–C | Estimates, homogeneous labels and forcing |

**Protocol_A tracked author verification.** This is an AI-authored paper. The [applications](verification/CLAIMS.md), [source record](verification/SOURCES.md), [computations](verification/COMPUTATIONS.md) and [findings](verification/FINDINGS.md) document the checks. Other instances of the same model family examined parts of earlier drafts. See [review scope](verification/REVIEW.md). No external peer review or formal verification is claimed.
