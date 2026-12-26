# Rows in a trimmed cover and a quotient obstruction

Work in ZFC. As in *Compact-hats*, let \(\mathrm{Win}(K)\) mean a
four-player win on binary stacks indexed by \(K\), with three distinct
guesses per player and one entirely correct announcement required. These
arguments give necessary conditions on a counterexample.

## A local obstruction at regular successors

The result here needs no scale. Suppose \(\lambda>\kappa\) is strong
limit of countable cofinality with \(2^\lambda=\lambda^+\), and
\(j:V\to M\) is an ultrapower with critical point \(\kappa\) closed
under countable sequences from \(V\). Write \(s=\sup j''\lambda^+\).
For a cardinal \(\rho<\lambda\), consider any
\[
 j''\rho\subseteq B\subseteq j(\rho),\qquad B\in M,\qquad
 |B|^M<j(\kappa).
\]
The space \(2^B\) and its elements below are computed in \(M\).
For an internal family \(W\subseteq 2^B\) let
\(\operatorname{Tr}(W)=\{p\mapsto w(j(p)):w\in W\}\) in \(V\).
Fix an infinite cardinal \(\nu<\rho\). Write \(D_\nu(B)\) for the
external collection of \(x\in 2^B\) constant on each fiber of
\(j(g)\upharpoonright B\) for at least one ground map \(g:\rho\to\nu\).
This collection is closed under finite Boolean operations, by coding
finitely many maps into one.

**Theorem.** If \(\neg\mathrm{Win}(\kappa)\), there is
\(\mu_*<\lambda\) such that whenever
\[
        \mu_*\le\mu<\lambda,\qquad \nu^\mu<\rho<\lambda ,
\]
then for every such \(B\) and every \(W\in M\) with
\(|\operatorname{Tr}(W)|^V\le\mu\),
\[
                   D_\nu(B)+W\ne 2^B .
\]
The sum is bitwise XOR. In particular, for all sufficiently large
\(\gamma<\lambda\) take \(\nu=2^\gamma\), \(\mu=\gamma\) and
\(\rho=\nu^+\). Even with \(W=\{0\}\) this asserts that there is
a single \(x\in 2^B\) for which every ground partition of \(\rho\)
into fewer than \(\rho\) cells has an image cell meeting both colors
on \(B\). One can require \(x\) to vanish on \(j''\rho\), by adding
the image of its ground trace, which belongs to \(D_\nu(B)\).

**Proof.** Suppose that the covering equality holds at arbitrarily
large \(\mu<\lambda\). Choose such instances
\((\mu_n,\nu_n,\rho_n,B_n,W_n)\) with \(\mu_n\) strictly increasing
to \(\lambda\). The sequences of internal sets are in \(M\) by countable
closure. Use the disjoint union \(B=\coprod_n B_n\), which has
\(M\)-size below \(j(\kappa)\). In \(V\) enumerate all sequences
\(\vec g=(g_n:\rho_n\to\nu_n)_{n<\omega}\) with repetitions as
\((\vec g_\xi:\xi<\lambda^+)\), using \(2^\lambda=\lambda^+\).
Let \(G\) be the image enumeration.

For each \(c<s\), in \(M\) define \(P_c\subseteq 2^B\) by the condition
that for some \(\xi\le c\), for every \(n\) the restriction \(x_n\)
can be expressed as \(u_n+w_n\), where \(w_n\in W_n\) and \(u_n\)
is constant on the fibers of \(G_\xi(n)\upharpoonright B_n\).
These sets increase and cover \(2^B\). Indeed for a given internal
\(x\), use the assumed equalities to choose the countably many
ground maps \(g_n\), and take \(\xi=j(\alpha)\) for a ground
index \(\alpha\) of this sequence. The internal membership statement
uses only witnesses available in \(M\).

We show that in \(M\) each \(P_c\) has a row of triples eventually
homogeneous for every one of its members. Fix \(c<s\). In \(V\) choose
\(\alpha<\lambda^+\) with \(c<j(\alpha)\), and write
\(\alpha=\bigcup_n L_n\) as an increasing union with
\(|L_n|\le\mu_n\). On block \(\rho_n\), give each position its vector
of values under \(g_{\xi,n}\) for \(\xi\in L_n\), together with its
bits on every member of \(\operatorname{Tr}(W_n)\).
The number of vectors is at most
\(\nu_n^{\mu_n} 2^{\mu_n}=\nu_n^{\mu_n}<\rho_n\).
Pick three distinct positions \(t_n\) with identical vectors.

Their images \(j(t_n)\) lie in \(B_n\). Every member of \(W_n\)
is constant on this triple, by the trace requirement. By elementarity
the triple is also in a single fiber of each \(G_\xi(n)\) for
\(\xi\in j(L_n)\). Each \(\xi\le c\) belongs to \(j(L_n)\) for
every sufficiently large \(n\), because \(j\) fixes \(\omega\).
Thus \((j(t_n):n<\omega)\), which belongs to \(M\), works for \(P_c\).
Choice inside \(M\) supplies all the rows together. The two-maxima
rule applied to the increasing cover \((P_c:c<s)\) proves a win in
\(M\) on \(B\), hence \(\mathrm{Win}(\kappa)\) in \(V\). \(\square\)

**Ultrafilter formulation.** Take a \(\kappa\)-complete fine
ultrafilter \(U\) on \(P_\kappa(\lambda)\), and
\(B=[z\mapsto z\cap\rho]_U\). In the successor instance with \(W=\{0\}\)
there is a list \(x_z:z\cap\rho\to 2\) such that for every \(H\in U\),
the graph on \(\rho\) joining \(p,q\) when some \(z\in H\)
colors these two positions differently has chromatic number \(\rho\).
Indeed a coloring with \(\nu\) colors is precisely a map \(g\) making
each \(x_z\) on \(H\) constant on its fibers. This is excluded by
Łoś's theorem. One may arrange that for each fixed \(p<\rho\),
\(x_z(p)=0\) for \(U\)-almost all \(z\) containing \(p\).

The hypotheses on \(\lambda\) and the availability of these fine
ultrafilters follow from strong compactness as in *Compact-hats*.
The cutoff \(\mu_*\) may depend on the ultrapower and on \(\lambda\).

## Putting a precise upper bound on row indices

Let \(\lambda>\kappa\) be strong limit of cofinality \(\omega\) with
\(2^\lambda=\lambda^+\). Let \(j:V\to M\) be a countably closed
ultrapower with critical point \(\kappa\) and an internal cover of
\(j''\lambda^+\) of \(M\)-size less than \(j(\kappa)\). Strong compactness
of \(\kappa\) supplies both hypotheses for such \(\lambda\), by
Solovay's theorem and fineness. Write
\[
s=\sup j''\lambda^+,\qquad \tau=\operatorname{cf}^M(s).
\]
Here and below an unqualified ground cardinal such as \(\lambda^+\)
means the ordinal computed in \(V\).

Choose strictly increasing regulars \(\rho_n\in[\kappa,\lambda)\)
cofinal in \(\lambda\), sufficiently spaced that there are
\(\mu_n\) increasing to \(\lambda\) with \(2^{\mu_n}<\rho_n\).
Use the position set \(K=\coprod_n\rho_n\). Let
\((y_\alpha:\alpha<\lambda^+)\) enumerate \(2^K\) and let
\((f_\alpha:\alpha<\lambda^+)\) be a strict cofinal scale for
\(\prod_n\rho_n\) under eventual domination. To obtain the scale,
enumerate the product in length \(\lambda^+\). Any family of at most
\(\lambda\) functions has a strict eventual bound by enumerating it
in length \(\lambda\) and exceeding the first \(\rho_{n-1}\) entries
at coordinate \(n>0\).

Choose a row \(t_\alpha\) of triples with \(t_\alpha(n)\) in block
\(n\) strictly above \(f_\alpha(n)\), eventually homogeneous for every
\(y_\xi\) with \(\xi\le\alpha\). Indeed, exhaust the segment through
\(\alpha\) by increasing families of sizes at most \(\mu_n\). In the
tail of block \(n\), choose three identical columns on the \(n\)-th
family. Write \(T=j(t)\) and \(Y=j(y)\).

Put \(q_n=\sup j''\rho_n\). The sequence \(q\) belongs to \(M\).
Choose any internal cover \(B\) of \(j''K\) of \(M\)-size less than
\(j(\kappa)\), trimmed by intersecting each block with \(q_n\).
For instance, transport the given cover by a bijection before trimming.
Then
\[
 I=\{\beta<j(\lambda^+):\ \bigcup_n T_\beta(n)\subseteq B\}
 \quad\text{satisfies}\quad j''\lambda^+\subseteq I\subseteq s .
\]
The first inclusion uses that \(j\) fixes the row length and each
triple is finite. For the second, if \(\beta\in I\), then
\(j(f)_\beta(n)<q_n\) for every \(n\). Choose \(h\in\prod_n\rho_n\)
with \(j(f)_\beta(n)<j(h(n))\) for all \(n\). For some ground
\(\alpha\), \(h<^*f_\alpha\), so \(j(f)_\beta<^*j(f)_{j(\alpha)}\).
Strict increase forces \(\beta<j(\alpha)<s\). In particular \(I\)
is an internal set with supremum exactly \(s\).

## A covering criterion modulo a Boolean algebra

Form in \(M\)
\[
 A=\{Y_\xi\!\upharpoonright B:\xi<s\}\subseteq 2^B.
\]
This is a Boolean subalgebra. For example, indices of the two operands
lie below some \(j(\alpha)\) for a ground \(\alpha<\lambda^+\).
The ground indices for Boolean combinations of the segment through
\(\alpha\) are bounded by some \(\gamma<\lambda^+\) by counting.
Transfer gives closure. In particular the quotient \((2^B,+)/A\)
is defined, with addition modulo two.

For an internal family \(W\subseteq 2^B\), its family of traces in
\(V\) is
\[
  \operatorname{Tr}(W)=
  \{\,p\mapsto w(j(p)):w\in W\,\}\subseteq 2^K.
\]

**Proposition.** Suppose that in \(M\) there is an increasing sequence
\((W_i:i<\tau)\) of families of colorings on \(B\) with
\[
        2^B=A+\bigcup_{i<\tau}W_i
   \quad\text{and}\quad
        |\operatorname{Tr}(W_i)|^V\le\lambda\quad(i<\tau).
\]
Then \(\mathrm{Win}(\kappa)\) holds in \(V\).

**Proof.** In \(M\) take an increasing cofinal sequence
\((c_i:i<\tau)\) in \(s\). For each \(i\) there is some
\(\beta\in I\) above \(c_i\) such that all members of \(W_i\) are
eventually homogeneous on \(T_\beta\), with individual thresholds.
Indeed the traces all occur in a single ground segment through some
\(\alpha<\lambda^+\). Increase \(\alpha\) until \(j(\alpha)>c_i\).
The row \(T_{j(\alpha)}\) uses only image points and works
simultaneously for the family. The asserted property of a particular
index \(\beta\) is absolute. Thus \(M\) can take the least such
\(\beta_i\) for every \(i\), with no need to collect the witnessing
image points in \(M\).

If \(x=Y_\xi\upharpoonright B+w\) with \(\xi<s\) and \(w\in W_k\),
then for all sufficiently large \(i\) one has \(i\ge k\) and
\(\xi<c_i\). Both summands are eventually homogeneous on \(T_{\beta_i}\),
hence so is \(x\). The two-maxima rule in *Compact-hats* now gives
\(M\models\mathrm{Win}(B)\). By monotonicity and elementarity this
implies \(\mathrm{Win}(\kappa)\). \(\square\)

In this proof one may replace the trace bound by the requirement
that each \(W_i\) is simultaneously eventually homogeneous on
arbitrarily late rows indexed in \(I\). In particular one can replace
\(W_i\) by its Boolean closure, or allow finite Boolean expressions
in the covering equality.

**Corollary.** If \(\tau=(\lambda^+)^V\) and \(\neg\mathrm{Win}(\kappa)\),
then for every such \(B\)
\[
      \left|\, (2^B,+)/A \,\right|^M>(\lambda^+)^V .
\]
Otherwise enumerate coset representatives in \(M\) with repetitions
in length \(\tau\) and take initial segments. Each proper initial segment
has at most \(\lambda\) members externally, so the proposition applies.
The bound also holds for the quotient by the larger internal subgroup
\[
 E=\{x\in 2^B:\ \text{for all sufficiently large }\beta\in I,\
                  x\text{ is eventually homogeneous on }T_\beta\}.
\]
To see this, in the proposition replace \(A\) by \(E\) and use
\(\beta_i\to s\) for the summand from \(E\).

The hypothesis \(\tau=(\lambda^+)^V\) has not been deduced from strong
compactness.

## Counting traces in the original algebra

There is a useful reformulation of the proposition, valid for every
\(\tau\). The decomposition with \(A\) holds for some chain as stated
if and only if \(2^B\) is itself the union of an internal increasing
chain of length \(\tau\) each of whose levels has at most \(\lambda\)
external traces.

Indeed for every \(\gamma<s\), the family
\(A_\gamma=\{Y_\xi\upharpoonright B:\xi\le\gamma\}\)
has at most \(\lambda\) traces. Bound \(\gamma\) by \(j(\alpha)\).
Exhaust the ground segment through \(\alpha\) by increasing sets
\(S_n\) of size less than \(\lambda\). Every trace arising from
\(j(S_n)\) is in the ordinary product-topology closure of \(S_n\),
by considering each finite set of ground positions and applying
elementarity. Positions with identical columns on \(S_n\) remain
identical on this closure, so the closure has size at most
\(2^{2^{|S_n|}}<\lambda\). As \(j\) fixes \(\omega\), these countably
many closures suffice for the bound. Now replace \(W_i\) by
\(W_i+A_{c_i}\) for an increasing cofinal sequence \(c_i\) in \(s\).
The reverse implication uses \(0\in A\).

The internal-chain requirement is essential to the argument. Taking
all colorings vanishing on the standard positions gives an external
family with one trace which covers the quotient, but there is no
reason for it to be in \(M\). In fact, if this entire family were
internal then the union of its supports would recover the complement
in \(B\) of \(j''K\).
