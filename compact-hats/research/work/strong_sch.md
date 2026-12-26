# Common scales give narrow slaloms on short cardinal intervals

Work in ZFC. For a sequence of sets, use eventual inclusion to compare
sequences of subsets. All eventual comparisons below allow finitely many
exceptional coordinates. A scale is a strictly eventually increasing,
strictly cofinal sequence.

## Theorem

Suppose for each \(n<\omega\) that \(w_n>\omega_1\) is regular,
\(D_n\) is a set of cardinality \(\delta_n\ge w_n\), and
\[
 A_n=\{\mu:w_n\le\mu\le\delta_n,\ \mu\text{ is a regular cardinal}\}.
\]
Suppose \(\tau\) is regular and
\[
          2^\omega\cdot\left|\prod_n A_n\right|<\min(\tau,\inf_n w_n).
 \tag{A}
\]
These two conditions are equivalent.

1. For every \((\mu_n)\in\prod_n A_n\), the product \(\prod_n\mu_n\)
   has a scale of length \(\tau\).
2. There are \(S_\alpha\in\prod_n[D_n]^{<w_n}\), for \(\alpha<\tau\),
   such that every \(x\in\prod_n D_n\) satisfies
   \(x(n)\in S_\alpha(n)\) for all sufficiently large \(n\), for all
   sufficiently large \(\alpha\). The cutoff in \(n\) may depend on
   \(\alpha,x\).

In fact the product scale hypothesis implies that the ordered set
\(\prod_n[D_n]^{<w_n}\) is \(<\tau\)-directed and the slaloms can be
taken increasing modulo finite. No bound on the finite distances
between successive endpoints is needed. The cardinality condition
displayed as (A) covers all countable intervals whenever
\(2^\omega<\min(\tau,\inf_n w_n)\).

### Necessity

Fix injections \(\mu_n\to D_n\). For every \(\alpha,n\) take the
supremum of the successors of the indices whose images belong to
\(S_\alpha(n)\). Regularity gives a value less than \(\mu_n\). The
resulting functions strictly dominate every fixed function eventually
for every sufficiently late \(\alpha\). Thin to a scale by recursion
using regularity of \(\tau\).

### Simultaneous bounds

Suppose the product scales exist. For each selector \(a\in\prod_n A_n\)
fix a scale \(f^a_\alpha\), \(\alpha<\tau\), for \(\prod_n a(n)\).
For \(\mu\in A_n\) put
\[
     b_\alpha(n,\mu)=
       \sup\{f^a_\alpha(n):a(n)=\mu\}<\mu.
\]
The strict inequality follows from (A) and regularity. For every
array \(h(n,\mu)<\mu\), all sufficiently late \(\alpha<\tau\) satisfy
\[
     (\forall^\infty n)(\forall\mu\in A_n)\quad
                        h(n,\mu)<b_\alpha(n,\mu).                 \tag{B}
\]
Indeed bound \(h\) along every selector and take a common cutoff in
\(\tau\), using (A). For fixed \(\alpha\) beyond it, failure on
infinitely many \(n\) would define one selector violating its own
eventual bound. In particular, a single \(b_\alpha\) works for any
family of fewer than \(\tau\) arrays, with separate cutoffs in \(n\).

### Cuts and decreasing ranks

It suffices to prove the conclusion with
\[
           L_n=\{(\mu,\xi):\mu\in A_n,\ \xi<\mu\}
\]
in place of \(D_n\). Indeed \(L_n\) has cardinality \(\delta_n\),
using the cofinality of the successor cardinals below a limit cardinal.
Fix \(n\) temporarily. A set \(C\subseteq L_n\) of size \(<w_n\) will
specify available cuts. At a point \((\mu,\xi)\) one can use any cut
\((\mu,\beta)\in C\) with \(\xi<\beta\). If \(\mu=w_n\), the point is
accepted. If \(\mu>w_n\), fix in advance, for each \(\mu,\beta\), an
injection
\[
           e_{\mu,\beta}:\beta\longrightarrow
                   \bigcup_{\nu\in A_n,\ \nu<\mu}\{\nu\}\times\nu,
\]
and move to \(e_{\mu,\beta}(\xi)\). The target has size at least
\(|\beta|\), both when \(\mu\) is a successor and when it is a limit.
All moves strictly lower the first coordinate.

Let \(r_C(z)\) be \(0\) if a finite choice of moves accepts \(z\),
and otherwise the least first coordinate reachable, including by zero
moves. Enlarging \(C\) never increases a rank. Let \(T(C)\) be the
accepted set. It has size \(<w_n\). For each nonempty finite sequence
of cuts the last cut accepts \(<w_n\) points, all earlier moves are
injective, and there are \(<w_n\) such finite sequences. Use regularity.

Given \(H\in[L_n]^{<w_n}\), for each \(z\in H\) of positive rank choose
a reachable node \((\mu,\xi)\) of least rank. Put
\[
     h_{C,H}(\mu)=\sup\{\xi+1:
              (\mu,\xi)\text{ is one of these chosen nodes}\}<\mu .
\]
An array of cuts exceeding all these values strictly lowers the
positive ranks of all points of \(H\) simultaneously.

### Directedness

Take \(\mathcal H\subseteq\prod_n[L_n]^{<w_n}\) of size \(<\tau\).
Start with \(C_0(n)=\varnothing\). At each stage \(\zeta<\omega_1\)
apply (B) to the family of arrays
\[
       h_{C_\zeta(n),H(n)}(\mu),\qquad H\in\mathcal H.
\]
For a common suitable \(\alpha\), adjoin all cuts
\((\mu,b_\alpha(n,\mu))\), \(\mu\in A_n\), to obtain \(C_{\zeta+1}(n)\).
At limits take pointwise unions, including at \(\omega_1\). The sizes
stay below \(w_n\) by (A), regularity and \(w_n>\omega_1\).

For fixed \(H\) and each stage, all but finitely many \(n\) have
strict improvement at every point of \(H(n)\) whose rank is positive.
If \(H(n)\not\subseteq T(C_{\omega_1}(n))\) on an infinite set \(B\),
choose one surviving point \(z_n\in H(n)\) for each \(n\in B\).
Its rank can drop strictly at only finitely many stages, since the
ranks form a pointwise nonincreasing sequence of ordinals. A countable
union of finite sets misses some stage below \(\omega_1\), contradicting
strict improvement at cofinitely many \(n\in B\) there. Thus
\((T(C_{\omega_1}(n)))_n\) is a common eventual upper bound.

### Capturing every point

By directedness, recursively build an eventually increasing sequence
\(C_\alpha\in\prod_n[L_n]^{<w_n}\) for \(\alpha<\tau\). At stage
\(\alpha\), take an upper bound on its predecessors and adjoin the
cuts \((\mu,b_\alpha(n,\mu))\) at every layer of every coordinate.

Fix \(x\in\prod_n L_n\). The vectors
\((r_{C_\alpha(n)}(x(n)))_n\) are nonincreasing modulo finite.
The number of possible vectors is at most
\[
                   \left|\prod_n (A_n\cup\{0\})\right|<\tau,
\]
by (A). Regularity gives one vector recurring cofinally often.
Monotonicity implies eventual stabilization modulo finite. Take
\(\alpha\) after stabilization, and apply (B) to
\(h_{C_\alpha(n),\{x(n)\}}\) to choose \(\beta>\alpha\).
At cofinitely many \(n\), \(C_\beta(n)\) contains \(C_\alpha(n)\)
and the new cuts strictly lower every positive rank of \(x(n)\).
Stabilization therefore implies the rank is zero at cofinitely many
\(n\). The slaloms \(S_\alpha(n)=T(C_\alpha(n))\) work.

When \(\delta_n^{<w_n}=\delta_n\), one can obtain a cofinal increasing
sequence in the entire ordered set of slaloms. Apply the singleton
conclusion with \([D_n]^{<w_n}\) itself as the set of possible values
and take coordinatewise unions of the resulting slaloms. Regularity
preserves the width bounds. The equality holds in the application below.

## Application to strong compactness

The singleton conclusion gives the desired game criterion.
If \(D_n={} ^{K_n}2\) and \(2^\gamma<|K_n|\) for all cardinals
\(\gamma<w_n\), choose three positions with identical columns on
\(S_\alpha(n)\). The resulting rows are eventually homogeneous on
every stack on every sufficiently late row. The two-maxima strategy
gives a win on the disjoint union of the \(K_n\).

Assume \(\kappa\) is strongly compact. Let \(\lambda>\kappa\)
be singular strong limit of countable cofinality, and take a
\(\kappa\)-complete ultrapower \(j:V\to M\) with critical point
\(\kappa\) and an internal cover of \(j''\lambda^+\) of internal
size \(<j(\kappa)\). For regular \(\kappa\le\rho\le\lambda^+\) use
\[
             d_\rho=\operatorname{cf}^M(\sup j''\rho),\qquad
             \tau=d_{\lambda^+}.
\]
The scale proposition of Compact-hats.tex says every increasing
sequence of regulars \(\rho_n\to\lambda\) yields a scale in \(M\)
of length \(\tau\) on \(\prod_n d_{\rho_n}\). The \(d_\rho\) are
strictly increasing. Indeed each is the least internal size of a
cover of \(j''\rho\), by the club argument of the local Solovay
proposition followed by an external bijection, and its external
cofinality is \(\rho\).

Suppose \(2^\gamma\le\gamma^{+\eta}\) for all sufficiently large
cardinals \(\gamma<\kappa\), with \(0<\eta<\kappa\). Put
\(b=\eta\) for finite \(\eta\), and \(b=\eta+1\) otherwise. If there
are unboundedly many regular \(\rho<\lambda\) such that every
\(M\)-regular between \(d_\rho\) and
\((d_\rho)^{+(b+\eta)}\) in \(M\) is equal to some \(d_\sigma\)
for regular \(\sigma<\lambda\), then the game is won at \(\kappa\).

To see this choose such \(\rho_n\to\lambda\) so that all selected
preimage intervals are disjoint and increasing. For finite \(\eta\)
each interval has finitely many preimages. For infinite \(\eta\),
fix a successful start \(w=d_\rho\). Its interval includes the regular
\(w^{+b}\). Take a later successful start \(w'\ge w^{+b}\) using
unboundedness and monotonicity. Its interval includes the regular
\((w')^{+b}\ge w^{+(b+b)}> w^{+(b+\eta)}\). The preimage of this
regular bounds the preimages of the first interval.
Work in \(M\) with \(w_n=d_{\rho_n}\), \(K_n=w_n^{+b}\) and
\(\delta_n=2^{K_n}\). By elementarity the arithmetic bound holds
through these cardinals. Thus \(2^\gamma<K_n\) for \(\gamma<w_n\)
and \(\delta_n\le w_n^{+(b+\eta)}\). The intervals have at most
\(|\eta|+\omega\) regulars each, so (A) holds by strong limitness
of \(\kappa\). The requisite scale for every selector follows from
the scale proposition in the outer universe, since its preimages
are increasing regulars cofinal in \(\lambda\). All the parameters
used in the game belong to \(M\) by countable closure. This gives
\(M\models\mathrm{Win}(j(\kappa))\), hence \(\mathrm{Win}(\kappa)\).

For fixed finite \(b\), a counterexample with
\(2^\gamma\le\gamma^{+b}\) eventually below \(\kappa\) thus requires
that the range of \(d\) have no runs of \(2b+1\) consecutive
\(M\)-cardinals sufficiently high below the relevant supremum.
Strong compactness alone has not supplied such runs.
