> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# First points, moving contacts and minimality

26 December 2026. I take the classical statement of [effective truncated Vojta, Theorem A](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L239-L249) as an input, only over $\mathbb Q$ for rational points. I have not independently replayed the formal proof.

## 1. Which uses of minimality can be ruled out?

Let $X/\mathbb Q$ be a soluble smooth cubic of Picard rank one. Write $H$ for a hyperplane and $h$ for logarithmic projective height. For every fixed $d$ and $0<\eta<1/4$ there exists $c>0$ such that arbitrarily high rational points $P$ satisfy **all** the following tests simultaneously. Test equations have degrees at most $d$ and joint logarithmic coefficient height at most $c h(P)$. Presentations and points use primitive integral vectors. The choices may depend on $P$.

* Every nonconstant rational selfmap given by four forms of degree $m$ without a common divisorial zero on $X$ is defined at $P$ and has $h(f(P))\ge h(P)$. If $m\ge2$, one has $h(f(P))\ge(m-\eta)h(P)$.
* Each polynomial $\sum_{i=0}^s G_i(x)Z^i$ with homogeneous coefficients of a common degree and irreducible of degree $s\ge2$ over $\mathbb Q(X)$ after dehomogenizing has no rational root at $P$. Its leading coefficient stays nonzero. This tests finite covers in primitive-element presentations.
* For every form $G$ cutting a reduced divisor of class $mH$ on $X$,
  $$
  G(P)\ne0,\qquad \sum_{v_p(G(P))=1}\log p\ \ge\ (m-\eta)h(P).
  $$
  A fixed set of primes may be omitted by shrinking the initial tolerance.

Thus fixed-degree nonconstant descent maps and finite covers of sublinear coefficient height cannot make minimality contradict bounded-degree moving contact inequalities. Constant outputs already specify rational witnesses. No claim here makes these arbitrarily high points globally minimal. The argument is about the strength of the tests on a single input.

## 2. Uniform auxiliary estimates

**Codimension two.** Fix the number $N$ of integer variables, bounds on degree and tuple length, and $\lambda>0$. For some $a,\sigma>0$, outside $O(T^{N-\sigma})$ vectors in $[-T,T]^N$, all integral polynomial tuples $U=(U_i)$ without a common polynomial factor and with coefficients at most $T^a$ satisfy
$$
 \max_i|U_i(y)|\ge T^{b-\lambda},\qquad \gcd_i U_i(y)\le T^\lambda,
$$
where $b$ is the maximum degree. The constant case is immediate. For one tuple choose a direction $v$ on a bounded grid with first coordinate one where a top form does not vanish. Write $y=z+tv$ with $z_1=0$. One $U_0$ has leading coefficient $C$ in $t$ with $1\le |C|\ll T^a$ independent of $z$. A bounded linear combination of the tuple is coprime to $U_0$ over $\mathbb Q(z)[t]$ by avoiding at most $b$ proper linear subspaces. The resultant $R(z)$ is nonzero of bounded degree and takes values of size at most $T^{O(1)}$. Zero slices cost $O(T^{N-1})$ vectors.

Otherwise the gcd divides $R(z)$. For each divisor $q\ge T^\lambda$ of $|R(z)|$, factor $U_0$ over $\overline{\mathbb Q}_p$ for each $p^j\Vert q$. The congruence $U_0(t)\equiv0\bmod p^j$ places $t$ in at most $b$ classes modulo $p^{\max(0,\lceil (j-v_p(C))/b\rceil)}$ by proximity to a root. CRT gives at most
$$
 O\bigl(b^{\omega(q)}(T(q/\gcd(q,C))^{-1/b}+1)\bigr)
$$
choices. The number of divisors and $b^{\omega(q)}$ are $T^{o(1)}$. Factoring over $\mathbb C$ likewise bounds the archimedean failures by $O_b(T^{1-\lambda/b}+1)$ per slice. Start with $a<\lambda/2$ and shrink it so the power saving survives the union over all coefficient lists.

**Moving radicals.** Under Theorem A the same type of exceptional vector bound holds for failure of
$$
 \log\operatorname{rad}|F(y)|\ge (b-\lambda)\log T
$$
simultaneously for all squarefree degree-$b$ polynomials with primitive integral coefficients at most $T^a$. A zero counts as failure. Here is the argument, including the exceptional-set issue.

Choose $n\lambda>4(N+1)$ and write $y_i=x+\delta_i$ with $\delta_1=0$. First work generically over any irreducible stratum of the squarefree coefficient space. Take a smooth projective model of it times the shifts, with parameter $w=(F,\delta)$. On a dense open its height is at most a constant times the original parameter height plus a constant, by the rational inverse. For strata not geometrically integral rational points lie on intersections of conjugate components.

Over this base take $\mathbb P^N_x$ and the reduced closure of the boundary
$$
 \prod_{i=1}^n F(x+\delta_i)=0.
$$
The generic fibre has degree $nb$ since no proper hypersurface is invariant under all translations. Resolve projectively preserving the smooth normal crossing open, obtaining $Y$ with reduced total boundary $D$. The log canonical degree on a general line in the generic $x$-fibre is $nb-N-1$, since the modification there takes place over codimension at least two.

Present $K_Y+D=A-B$ with $A,B$ globally generated and $B$ very ample. Compose these maps with the birational inverse and divide out common polynomial factors on the generic $x$-fibre. Their degrees satisfy $b_A-b_B=nb-N-1$ by the general-line computation. After shrinking the base these presentations have the indicated degrees, each with no common factor, and logarithmic coefficient height $O(h(w)+1)$. The codimension-two estimate on $[1:x]$ applies to the numerator tuple with tolerance $1/4$. Some polynomial has full degree after dehomogenizing, since there is no common factor $x_0$. Thus, for $h(w)$ sufficiently small relative to $\log T$,
$$
 h_{K_Y+D}\ge(nb-N-1-1/2)\log T-O(h(w)+1),
 \qquad h_B\le b_B\log T+O(h(w)+1).
$$
The truncated count is at most $\sum_i\log\operatorname{rad}|F(y_i)|+O(h(w)+1)$. Indeed the isomorphism over the boundary complement spreads out over a localization of $\mathbb Z$. Outside those fixed primes and primes where the parameter leaves its chart or open, reduction into the boundary requires a displayed factor to vanish, since the vectors are integral. The latter parameter exclusions divide fixed nonzero evaluations and normalization denominators of total logarithmic size $O(h(w)+1)$.

Apply Theorem A with error bundle $B$ and $\epsilon b_B<1/2$. Failure of the radical inequality for every $y_i$ now contradicts it off the proper exceptional set for sufficiently small $h(w)/\log T$ and large $T$. Include exceptional sets of the height presentations and the zeros of the factors. On a dense open of the given coefficient stratum the exceptional locus in $(x,\delta)$ lies on a nonzero polynomial of bounded degree. Pull back the closed exclusions and keep a nonzero coefficient nonvanishing. Repeat on the proper coefficient complement. Noetherian induction gives finitely many cases and uniform bounds on all degrees and required tolerances.

Choose $\alpha>0$ sufficiently small for all these arguments with shifts $O(T^\alpha)$ and coefficients at most $T^a$, initially $a\le\alpha$. Remove the uniform exceptional vectors from the codimension-two estimate. In each cube of side $L=\lfloor T^\alpha\rfloor$, the $n$-fold Cartesian power of the remaining bad set for one fixed $F$ lies on the bounded-degree nonzero polynomial just obtained, after the invertible change to tuple coordinates. If there were more than $C L^{N-1}$ bad vectors in this cube for sufficiently large fixed $C$, the grid bound would force every polynomial of that bounded degree vanishing on them to be zero. Apply this successively to the $n$ blocks for a contradiction. Summing costs $O(T^{N-\alpha})$ per $F$. Shrink $a$ once more to take the union over coefficient vectors.
