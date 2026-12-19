# Research guide for both papers

## Starting point

The motivating question asks for a natural finite principle that reflects the strength of large cardinals. The discussion around Elliot Glazer's question, in particular the comments by @ModelOfTheory on monogenic shelves and the endomorphisms of the inverse limit, suggested looking beyond the distinguished first row. The problem is to read a threshold from the algebra itself and to understand how representative its extremal behavior is.

The contributor supplied [Laver_geometry.tex](research/Laver_geometry.tex) and [Braid_dynamics.tex](research/Braid_dynamics.tex). These are the original working notes, preserved byte for byte in commit `6ea7b23` and in the [manifest](SHA256SUMS). They include the original proofs, examples and bibliography. They predate the edits in the current [geometry](manuscript/laver-geometry.tex) and [braid](manuscript/braid-dynamics.tex) papers. The originally linked PDFs and Laver_checks.py were unavailable. The new programs were written from the definitions. No earlier computation log, private conversation or complete history of the original discovery is represented here.

## From row frequencies to geometry

The original first theorem concerns strict image drops. In this revision the first theorem addresses the question in [Biane §8](https://www.mat.univie.ac.at/~slc/wpapers/s80biane.pdf#page=20). Existence of each limit permits escape of all mass. The argument instead couples the exponents at all levels by one binary expansion. The height law then follows from translating the parameter by one. This shift is essential when comparing heights with image sizes.

* [Section 3](manuscript/laver-geometry.pdf#page=4) derives the carry identity by inserting full blocks in reversed numbering. It treats the zero high part separately and supplies the simultaneous induction that constructs the rows used at the next scale. This makes the finite ingredients of Hu's argument inspectable independently of the arithmetic comparison.
* [Proposition 8](manuscript/laver-geometry.pdf#page=7) originally tested positions $D-4jd$ against a bound of $4d$. The largest possible input length is $2D$. At a cut $s\ge2d$ this already fits $s+2D-d$. Compression to $2d$ therefore suffices. Spacing by $2d$ gives $d/2-1$ tests, and the exponent of $u$ in the numerator improves from $d-5$ to $d-3$. The new recurrence gives dimension $11/12$ and rate $1/36$, replacing $31/32$ and $1/96$.
* [The mass at four](manuscript/laver-geometry.pdf#page=9) uses one more threshold in the five-step estimate. At the fifth step the paths with incoming exponent at most four can use the full count at level 20. For inputs five through eight the extra good byte when the intermediate exponent is two compensates for the omitted all-ones upper byte. These improvements replace the interval $(0.52455,0.52970)$.
* [Lemma 14](manuscript/laver-geometry.pdf#page=11) handles the opposite quantifier. A finite reset controls only bounded incoming values. The mixed blocks at successive higher cuts keep those values bounded simultaneously with positive probability. The proof now specifies which tests each finite truncation uses. [Theorem 19](manuscript/laver-geometry.pdf#page=13) concerns metric comparisons of isomorphic copies under LT. It uses a noneffective list of total programs.

## From one strand to a pair of colors

The [braid paper](manuscript/braid-dynamics.pdf) distinguishes time to a first zero from time to the axes. Its reduction combines all strands other than the earliest minimum into one ordered product. In particular their product already changes during the selected strand's pass. Waiting until that strand next returns to the front would give an off-by-one risk. The revised proof tracks both times and identifies the exact ceiling involving two-strand survival. Using the two-strand bound to start induction also improves the upper estimate for arbitrary words. The finite examples illustrate where width changes survival even though the number of twists agrees.

## Work still worth doing

Check the source editions and the proofs listed in the [findings](verification/FINDINGS.md). The [inventory](verification/CLAIMS.md) identifies the uses of the numerical evidence. Open problems include linear growth of $-\log_2\omega_k$ for $k\equiv1\bmod4$, the growth exponent of the number of period doublings, and whether the generator pair always attains worst twist time. The latter question is distinct from the reduction to width two. See [Van Name's comparison](https://mathoverflow.net/questions/325058/growth-rate-of-the-critical-points-of-the-fibonacci-terms-t-nx-y-vs-t-n).

## What changed in the Lean proofs

The [supplement](formal/README.md) was added after the paper drafts at `73ed6f6`. In [Classification](formal/Classification.lean), let $N$ be the first return time of the generator cycle. Suppose $d$ is a power of two dividing $N$ with $d<N$. Compare the last $2d$ positions with the standard table of size $2d$. Its nonzero row periods divide $d$, so shifting by $N-2d$ preserves those rows. If $N$ leaves remainder $d$ modulo $2d$, evaluation at the return gives a nonzero idempotent. The row comparison excludes this. Hence $2d$ divides $N$, and iteration forces $N$ to be a power of two. This proves the cyclic identification directly.

For $f=L_a$, the value $f^r(a)$ itself witnesses a strict image drop whenever it is nonzero. Every value in the next image lies in its row. By the strict increase before the last zero, that row omits its own nonzero index. See [drop_iff](formal/Height.lean).

In [Twist](formal/Twist.lean) split a coloring as a left list, a distinguished strand and a right list. Track the color the strand will have on reaching the front, together with the product of the two lists in order. Every pass while the left list is nonempty preserves both entries. The pass at the front updates the pair by two crossings. This accounts for a whole revolution starting anywhere, even when the distinguished strand starts last.
