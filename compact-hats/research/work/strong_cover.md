# Traces of internal subcubes and covers of the zero-trace kernel

These observations are auxiliary to the positive proof in
*strong_pcf.tex*. They explain what happens if one tries to handle
the error between a coloring of an ultrapower seed and its ground
trace directly. They do not need pcf theory.

Let \(j:V\to M\) be a \(\kappa\)-complete ultrapower of critical point
\(\kappa\), and let \(B\in M\) satisfy
\(j''\lambda\subseteq B\subseteq j(\lambda)\), \(|B|^M<j(\kappa)\).
For \(w\in ({}^B2)^M\) write \(\mathrm{tr}(w)(i)=w(j(i))\). Write
\(E=\{w\in({}^B2)^M:\mathrm{tr}(w)=0\}\).
This last class is defined in the ground universe.

Suppose \(\rho\le\lambda\) is infinite and \(j''\rho\notin M\). Every
internal subset of \(j''\rho\) has external size \(<\rho\). Indeed, from
an internal subset of external size \(\rho\), take a ground bijection
of its preimage onto \(\rho\) and apply the lifted bijection to the
subset, obtaining \(j''\rho\in M\).

Partition \(\lambda\) into \(\rho\) sets \(C_i\) of size \(\lambda\).
In \(M\) put \(B_\beta=B\cap j(C)_\beta\) for \(\beta<j(\rho)\), and write
\[
 d=\min\{|X|^M:X\in M,\ j''\lambda\subseteq X\}.
\]
Each \(B_{j(i)}\) covers \(j''C_i\) and hence has internal cardinality
at least \(d\), by a ground bijection. The internal set
\(\{\beta:|B_\beta|^M\ge d\}\) contains \(j''\rho\), so also contains
a nonstandard index \(\beta\). This \(B_\beta\) misses \(j''\lambda\),
and the entire internal subcube of colorings supported on \(B_\beta\)
lies in \(E\). This is a statement about dimension. On \(B\) a player
could predict zero on three standard coordinates and win on \(E\).

## One internal family

Let \(\mathcal S\in M\) be a family of subsets of \(B\), and suppose
\(W\in M\) contains \(1_Z\) for every \(Z\in\mathcal S\) disjoint from
\(j''\lambda\). Then for all but fewer than \(\rho\) indices \(i<\rho\),
\[
       \forall Z\in\mathcal S\quad
       Z\subseteq B_{j(i)}\ \Longrightarrow\ 1_Z\in W .
\]
Indeed, the internal set of \(\beta\) for which this test fails on
\(B_\beta\) is contained in \(j''\rho\). If \(W\supseteq E\), take
\(\mathcal S=(\mathcal P(B))^M\). On every unexceptional standard block
the whole internal subcube lies in \(W\). Its traces contain every
ground coloring supported on \(C_i\), by restricting \(j\)-images.

For a different version assume \(\rho\ge\kappa\) and take
\(\mathcal S=([B]^{<\kappa})^M\).
There is a ground \(Y\subseteq\lambda\) of size \(<\rho\) such that
\(1_{j''a}\in W\) for every \(a\in[\lambda]^{<\kappa}\) disjoint from \(Y\).
Otherwise there are \(\rho\) pairwise disjoint omitted sets \(a_i\)
by recursion, using regularity of \(\kappa\) if \(\rho=\kappa\).
Then the internal set
\[
 \{\beta<j(\rho):j(a)_\beta\subseteq B,\
     |j(a)_\beta|^M<\kappa,\ 1_{j(a)_\beta}\notin W\}
\]
is exactly \(j''\rho\). Each \(j(a_i)=j''a_i\), and no nonstandard
\(j(a)_\beta\) contains a standard point, by disjointness and transfer.
This is a contradiction.

## Arbitrary increasing towers

Let \(\lambda\) be strong limit of cofinality \(\theta<\kappa\). A row
is a sequence of triples of distinct positions of length \(\theta\).
It handles a family if each member is constant on all sufficiently
late triples, with individual thresholds.

Suppose \((W_\xi:\xi<\zeta)\in M\) is increasing and
\(E\subseteq\bigcup_{\xi<\zeta}W_\xi\). If for \(\rho\) many standard
blocks \(B_{j(i)}\) every \(W_\xi\) admits a row inside that block
handling it, then \(\mathrm{Win}_3(\kappa)\).

Indeed, let \(D\in M\) consist of the \(\beta<j(\rho)\) for which
at every stage a row inside \(B_\beta\) handles the stage. By the
size observation \(D\) contains a nonstandard \(\beta\). In \(M\)
choose one such row per stage. For each internal stack on \(B_\beta\),
its zero extension lies in \(E\), thus in some \(W_\xi\). The stack
is therefore handled by all sufficiently late rows. This statement
quantifies only over the internal stacks on \(B_\beta\) and the rows,
so holds in \(M\). The two-maxima strategy gives a win on \(B_\beta\)
with positions restricted to that block. Monotonicity and elementarity
give the claimed win.

In particular the criterion applies whenever each
\(|\mathrm{tr}[W_\xi]|^V\le\lambda\), since each standard block can
use the lift of a ground row handling all those traces. It also works
for larger trace classes. For \(\rho<\lambda\), choose a partition
\((K_a:a<\theta)\) of \(\lambda\) with increasing sizes cofinal in
\(\lambda\), and increasing \(\mu_a\) cofinal in \(\lambda\) with
\(2^{\mu_a}<|K_a|\). Partition each sufficiently large \(K_a\) into
\(\rho\) pieces of size \(|K_a|\), so each \(C_i\) contains one such
piece per large \(a\). Suppose each trace class is eventually covered
by at most \(\lambda\) ground slaloms. Here a slalom specifies a
partition of each \(K_a\) into at most \(2^{\mu_a}\) classes, and
catches profiles constant on each class for all sufficiently large
\(a\). At \(a\) take the common refinement of the first \(\mu_a\)
slaloms for that stage. The number of classes is still at most
\((2^{\mu_a})^{\mu_a}=2^{\mu_a}\), so three positions in each
\(C_i\cap K_a\) lie in a common class. Their images supply a row
for the stage on every standard block.

The tower criterion requires an internal tower. Ordering the traces
externally supplies no such internal object by itself.
