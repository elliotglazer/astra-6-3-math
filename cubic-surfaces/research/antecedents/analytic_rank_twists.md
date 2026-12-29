> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Signed Artin multiplicities on one family of scalar twists

Local research note, 27 December 2026. The result below makes many ranks large on one scalar, even after further scalar changes from a specified subfield. It retains a given first Selmer class. It leaves the final integral Selmer comparison open.

## 1. A uniform parity construction

Let $F$ be a number field with $\mu_3\not\subset F$, and $\chi$ its quadratic cyclotomic sign. Take any finite family $B_j/F$ of signed Eisenstein abelian varieties. Thus $\sigma$ over $F(\mu_3)$ satisfies $1+\sigma+\sigma^2=0$ and $g\sigma g^{-1}=\sigma^{\chi(g)}$. Use an invariant polarization, obtained if necessary by summing its translates. Write $d_j=\dim B_j$, $B_{j,u}$ for scalar twisting by $u\in F^\times/F^{\times3}$, and
$$
 R(B/E)=\operatorname{rank} B(E)+\operatorname{corank}_{\mathbf Z_3}\Sha(B/E)[3^\infty].
$$
Count the odd-dimensional entries by $m\ge1$, and take $h=\lceil\log_2 m\rceil$ and $n\ge\max(1,h)$. Fix an initial scalar $u$ and any finite set $S$ at which it must be retained. The construction gives extensions $F\subset K\subset k$ of degree prime to three, still avoiding $\mu_3$, and $b\in K^\times$, $s\in k^\times$ with $t=ubs$ satisfying the following.

* The class of $t$ agrees locally with $u$ at every place over $S$.
* Simultaneously for all odd-dimensional $B_j$,
$$
                            R(B_{j,t}/k)\ \ge\ 3^{n-h}.
$$
For a common prime-to-three polarized model one may get $3^n$ for every such entry. The same applies under the absolute parity hypothesis in C23 §7 (earlier note `result.md`).
* If the cubic-surface first mark is Selmer for $J_u/F$ and is locally zero at places admitting a rational line, we can keep it Selmer for $J_t/k$. The construction also allows further multipliers from $K^\times$ locally cubes at the fixed exceptional places and supported modulo cubes at fresh good primes split in the sign field. To retain the mark ask also for splitting in the original line field at this fresh support. These changes preserve all the stated rank bounds.
* The proof of the $R$-bounds uses only isogeny parity and ordinary representation theory. The finiteness assertion cited in VII, theorem thm:bsd (earlier note `7.tex#L155`) turns them into Mordell–Weil bounds. The individual Artin orders are identified by VIII, theorem th:component (earlier note `8.tex#L2630`). I use these preprint results as stated, without an independent certification of their proofs. No central nonvanishing or global functional equation is assumed.

The optional input on the first mark uses the usual signed geometric identification as in C01 §§1–2 (earlier note `result.md`). No claims on choice of an initial scalar or on geometric inputs are needed for the rank argument. In particular the result applies to a finite list of factors already defined over the working field with the signed action. It does not assume that arbitrary geometric projectors descend.

### Fields with independently selectable inertia

Enlarge $S$ to include primes at most five, infinity, bad reduction, the support of $u$, and ramification of the line field and of the residual data. Fix $E/F$ finite Galois containing those data and $\mu_3$. There exist distinct good finite primes $q_T$ for all $T\subseteq\{1,\ldots,n\}$ with Frobenius of two-power order in $E$ and $\chi=-1$. Indeed take the odd part of the order as a power of any negative element and apply Chebotarev. Such a Frobenius fixes a line, by the odd size of the set of 27 lines.

Choose $n$ linearly disjoint quintic splitting fields with group $S_5$, jointly disjoint from $E$. In coordinate $i$ require these local actions.

* At $S$, require the action to be trivial for trivial $\chi$, and a transposition through the sign field otherwise.
* At $q_T$ for $i\in T$, take the splitting field of $(x^3-\pi)(x-a)(x-b')$ with $\pi$ a local uniformizer and distinct suitable local $a,b'$. The inertia group has order three. The other element of the local quotient acts by reflection, so the discriminant character equals $\chi$. Use the very same local cubic for all these coordinates.
* At $q_T$ for $i\notin T$, use the transposition through the unramified sign field.
* At all remaining primes require no inertia divisible by three.

Here are details for the last requirement. Impose also a 5-cycle at a fresh unramified prime and a tamely ramified transposition at a separate private prime for each field, with the other fields split there and $E$ unramified. The resulting transitive group is $S_5$ since the conjugates by a 5-cycle of a transposition generate it. The private inertia element normally generates that factor alone, proving the disjointness claim. For each coordinate use $f(x)-z$ for a fixed monic quintic, integral away from one auxiliary prime, with zero constant term and a variable $z$. First approximate the required separable local quintics by choosing the four nonconstant lower coefficients of $f$ and provisional local constants, with integral roots or integral defining polynomials. Splitting action is locally constant by Krasner's lemma. We can and do make the four critical points simple with distinct critical values in characteristic zero, a nonempty Zariski open condition on the coefficients. Away from finitely many primes the same holds after reduction. At any remaining exceptional prime away from the prescribed ones, the residue field has size greater than five and $f'$ is nonzero. We may choose $z$ avoiding at most four critical values there. Choose the global $z$ as in the next paragraph. Elsewhere the reduction has at most one double root, hence the inertia embeds into $S_2$ by Hensel factorization over the maximal unramified field.

For clarity, simultaneous approximation in the preceding construction can always use one extra prime $v_*$ of residue characteristic greater than five outside the lists. Choose the coefficients of $f$ in the ring of $v_*$-integers, dense at every given finite list away from $v_*$ including infinity by strong approximation for the additive group. Impose the finite conditions on $z$ in that same ring, and also the real and complex approximations. The approximants can have arbitrarily large denominator at $v_*$. Indeed a nonempty open bounded box specifying all these conditions contains infinitely many such elements by density and only finitely many with bounded denominator. Make $-v_*(z)$ so large that all coefficients of $x,\ldots,x^4$ lie strictly above the Newton line from $(0,v_*(z))$ to $(5,0)$. After scaling by a fifth root of $z$ the reduction is $X^5-1$, separable in this characteristic, so the inertia has order dividing five. This proves the last requirement with no archimedean restriction omitted.

Let $\Delta_i$ be the discriminant square classes and put $K_0=F(\sqrt{-3\Delta_i}:1\le i\le n)$. This multiquadratic extension splits at $S$ and all $q_T$. It avoids $\mu_3$ by disjointness. Use $K=K_0$, or first take one additional quadratic extension of $K_0$ split at the fixed exceptional places, including the $q_T$, and disjoint from the compositum, by imposing one fresh ramification. Write $L$ for the compositum over $K$ of the quintic splitting fields and $\mu_3$. Then
$$
 G=\operatorname{Gal}(L/K)=\{(g_i)\in S_5^n:\text{all signs agree}\},\qquad
 G^+=\operatorname{Gal}(L/K(\mu_3))=A_5^n .
$$
The common sign is $\chi$. In each factor choose $P_i=\langle(123)\rangle$, put $P=\prod_i P_i$, $c=((12),\ldots,(12))$, and $H=P\rtimes\langle c\rangle$. Set $k=L^H$. Thus $[k:K]=20^n$ and $\mu_3\not\subset k$. A character $\theta:P\to\mu_3$ nontrivial on each $P_i$ gives $s\in k^\times/k^{\times3}$ cutting out $L^{\ker\theta}$ over $k(\mu_3)$. This follows by restriction in $H^1(k,\mu_3)$ since conjugation and the coefficient action both invert and the quadratic index is prime to three. At $S$ this class is locally a cube, since every decomposition group in $L/K$ there has order at most two. Away from $S$ and the $q_T$ the class is unramified by the inertia construction.

### The parity switches over $K$

For each $T$ select one $w_T$ of $K$ over $q_T$. Prescribe an arbitrary binary vector $(x_T)_T$. Choose $b\in K^\times$ with valuation $1\bmod3$ at the selected $w_T$ where $x_T=1$, locally a cube at the other $q_T$-places and over $S$, and only one further possible support prime $r$, split completely in $EK/K$. Take a ray modulus imposing local cubes at the specified cube places and omitting all selected active primes. In the ray class group modulo cubes the product of the selected active primes determines a class. Choose $r$ in its inverse class and split in $EK$. Chebotarev allows this since each selected Frobenius has two-power order on $EK$ and is therefore trivial on the common elementary abelian three-extension. The resulting principal ray ideal up to an ideal cube gives $b$. The extra prime can avoid all fixed ramification. At $q_T$ and $r$ the first line mark is locally zero. Away from the listed places, a good unramified scalar and unramified residual class satisfy the first Kummer condition. At $S$ use restriction of the original local Kummers. This proves the claim about preserving the mark.

For $I\subseteq\{1,\ldots,n\}$ let $\rho_I$ be the external tensor of the deleted five-letter permutation representation $\rho_4$ in coordinates $I$ and the deleted six-letter representation $\rho_5$ on Sylow-five subgroups in the other coordinates. Both are absolutely irreducible on $A_5$. The actions are doubly transitive, since for the six letters a Sylow-five subgroup acts transitively on the five others, its normalization of another Sylow-five subgroup being impossible. Hence the tensors remain absolutely irreducible on $G^+$ and are pairwise distinct there.

Write $M(B/L)$ for the direct sum of $B(L)\otimes\mathbf Q_3$ and $V_3\Sha(B/L)$, the rational Tate module of its divisible part. Its dimension of invariants over each intermediate field equals $R$ over that field by restriction and transfer after inverting three. Indeed on $H^1$ the two composites are degree and the sum of conjugates, and local triviality is respected. Put
$$
 a_{j,I}(b)=\dim_{\mathbf Q_3}\operatorname{Hom}_G(\rho_I,M(B_{j,ub}/L)).
$$
Then
$$
       a_{j,I}(b)-a_{j,I}(1)
             \equiv d_j\sum_{T\supseteq I}x_T\pmod2.                 \tag{1}
$$

Expand $\rho_I$ by deleting one trivial character in each coordinate. Each remaining permutation product is transitive, since $G^+$ is transitive on it. Its multiplicity is $R$ over the corresponding letter field. The relative parity formula of C23 §7 (earlier note `result.md`) applies after base change to each such field. No individual perfect polarization is needed for that formula. Only the primes over active $w_T$ can change parity. A prime with ramification index three absorbs the scalar valuation and contributes zero. The other primes correspond to Frobenius orbits on inertia-fixed letters. A prime there is inert in the cyclotomic extension exactly if the orbit has odd length, so the parity cost is $d_j$ times the number of inertia-fixed letters modulo two. In one five-letter action there are two fixed letters for ramified inertia and five for trivial inertia. In one six-letter action the numbers are zero and six, since a normalizer of a Sylow-five subgroup has order twenty. For a product the counts multiply, even with diagonal inertia. Taking the inclusion-exclusion after deleting the trivial characters gives cost $d_j$ if $I\subseteq T$ and zero otherwise. This proves (1). Fresh split support changes none of these parities.

For odd $d_j$ the map $x\mapsto(\sum_{T\supseteq I}x_T)_I$ is invertible over $\mathbf F_2$ by triangularity. Give each such $j$ a different pattern $I_j\subseteq\{1,\ldots,h\}$. For all $I$ with $I\cap\{1,\ldots,h\}=I_j$, request $a_{j,I}(b)$ odd. Each $I$ carries at most one request. Equation (1) realizes the requests regardless of all the initial parities. One can use the finite list of all $x$ without computing them. If the entries have prime-to-three polarizations or satisfy the absolute formula of C23 §7, doubling old places by the extra quadratic extension above makes every $a_{j,I}(1)$ even. Each relevant letter field is obtained from its counterpart over $K_0$ by the same quadratic base change and all old local terms occur twice. Good unramified terms vanish. In this case activating just $T=\{1,\ldots,n\}$ gives all $a_{j,I}(b)$ odd for odd $d_j$.

### Passage from the tensors to a single twist

The deck generator makes $M=M(B_{j,ub}/L)$ a vector space over $\mathbf Q_3(\mu_3)$ with $G^+$ linear and $c$ semilinear. The operator $\lambda=\sigma^2-\sigma$ is invertible after rationalization and intertwines the two extensions of each $\rho_I|_{G^+}$ to $G$. Thus the multiplicity of $\rho_I|_{G^+}$ in $M$ as a $\mathbf Q_3(\mu_3)$-representation equals $a_{j,I}(b)$. Explicitly the dimension over $\mathbf Q_3$ of its multiplicity space is twice $a_{j,I}(b)$ by induction from $G^+$ and the sign intertwiner. On a nontrivial character of $P_i$, $\rho_4$ has multiplicity one and $\rho_5$ has multiplicity two. Passing to the $\theta$-eigenspace, or its inverse per twist convention, and descending the semilinear involution gives
$$
 R(B_{j,ubs}/k)\ \ge\ \sum_I 2^{n-|I|}a_{j,I}(b).
$$
Indeed the eigenspace is $c$-stable, and its fixed subspace has $\mathbf Q_3$-dimension equal to its $\mathbf Q_3(\mu_3)$-dimension by quadratic descent. This agrees with the $H$-invariants of the twisted module. The requested terms for any fixed $j$ have total weight $2^{h-|I_j|}3^{n-h}$. The all-odd case has weight $3^n$. This finishes the bound.

By VIII, definition def:component and theorem th:component (earlier note `8.tex#L2589`), with the stated finiteness input the integers $a_{j,I}(b)$ are the vanishing orders at one of the corresponding Artin $L$-functions over $K$. A $K$-defined projector in $\operatorname{End}^0_K(A)\otimes\mathbf C$ is allowed there, so one can read off each descended factor individually, with its correct multiplicity. A rational projector on a repeated product just reads the corresponding copies of the same point space. It does not assert independence after integral reduction. The rank lower bound above is driven by parity before making the analytic identification. The sufficiently-large-prime prescriptions in VIII §14 (earlier note `8.tex#L7056`) give no extra condition on this fixed three-primary reduction.

## 2. Obstruction for disjoint auxiliary representations

Let $\mathcal O=\mathbf Z_3[\mu_3]$, $D=\mathbf Q_3(\mu_3)$, $\lambda=\zeta^2-\zeta$. On $U=\operatorname{Ind}_{P}^{G^+}\theta$ use the invariant Hermitian form with coset coordinates orthonormal. The number $N=[G^+:P]=20^n$ is a unit. Let $\mathbf 1$ be the all-ones vector in chosen coordinates. Its reduction is invariant, independent of the coordinate trivializations by $\mu_3$.

Take an absolutely irreducible $D$-representation $V$ of $G^+$, any equivariant maps $A_i:V\to U_D$, and vectors $v_j\in V$. Suppose all $A_i(v_j)$ lie in $U$ and are constant modulo $\lambda$, with constant $C_{ij}$. Then $\operatorname{rank} C\le1$. Indeed choose a nondegenerate invariant Hermitian form $h$ on $V$, for instance the pullback along one map with nonzero constant. Its norm on the corresponding vector is a unit and its radical is invariant, hence zero. Schur's lemma gives
$$
  \langle A_i(v_j),A_{i'}(v_{j'})\rangle
                    =a_{ii'}h(v_j,v_{j'}).
$$
With rows $(i,i')$ and columns $(j,j')$ this integral matrix has rank at most one over $D$, so all two-by-two minors vanish on reduction, including in the presence of denominators. Its reduction is $N(C\otimes\overline C)$ in this ordering. Distinct nonisomorphic absolutely irreducible sources cannot each supply a nonzero constant either, since their images are orthogonal whereas $N$ is a unit.

There is also a second-digit restriction. Fix $A,v$ with $A(v)\equiv\mathbf1$. If $W\in\lambda U$ is orthogonal to $A(v)$, then
$$
             N^{-1}\sum_{\gamma}(W/\lambda)_\gamma
                      \equiv0\pmod{\lambda}.                        \tag{2}
$$
This follows by dividing the actual inner product before reducing. For another map $B$ with $B(v)\in\lambda U$, set $\tau=\langle B(v),A(v)\rangle/\langle A(v),A(v)\rangle$, using linearity in the first slot. Then $\tau\in\lambda\mathcal O$ and $(B-\tau A)(V)$ is orthogonal to $A(V)$ by Schur. For any $x$ with $A(x)\equiv a\mathbf1$ and $B(x)\in\lambda U$, (2) forces the average of $B(x)/\lambda$ modulo $\lambda$ to be $(\tau/\lambda)a$. When the maps and $v$ are fixed by the compatible semilinear involution, $\tau\in\mathbf Q_3$ so $\tau\in\lambda^2\mathcal O$ and this average is zero. Adding outputs from orthogonal constituents does not alter this test if the combined difference is divisible by $\lambda$ in $U$.

For a disjoint auxiliary group the original classes can be tested on the joint kernel where their values are constant across cosets. The rank-one obstruction then applies to any proposed matrices satisfying the displayed hypotheses on those evaluations. It does not exclude classes inflated from the auxiliary group itself, or outputs whose integrality only holds for sums and cannot be tested on separate entries. Multiplying tensor factors to make one functional vanish to order two on the orbit of a leading vector still leaves (2) intact.

## 3. Exact descent removes the apparent rank gain

There is a stronger obstruction specific to the construction in §1. Put $D_i=A_4\subset A_5$ on the first four letters, $Q_i=V_4\triangleleft D_i$, $D_0=\prod_iD_i$, $Q=\prod_iQ_i$. Then $D_0=Q\rtimes P$ and $c$ normalizes both $Q$ and $D_0$. Consequently $\theta$ extends to $\widetilde\theta$ on $D_0$ with kernel containing $Q$, compatibly with inversion by $c$. Set
$$
  k_0=L^{D_0\rtimes\langle c\rangle},\qquad
       [k_0:K]=5^n,\quad [k:k_0]=4^n.
$$
The Kummer class of $s$ descends to a scalar $s_0\in k_0^\times/k_0^{\times3}$ by the same quadratic restriction argument. This also holds after every scalar switch from $K$. Write $t_0=ubs_0$.

For any first class on $J_{t_0}$ restricting to the given mark, genuineness over $k$ is equivalent to genuineness over $k_0$. Indeed the obstruction is killed by three in $H^1(k_0,J_{t_0})$ and restriction followed by transfer multiplies it by $4^n$. The same statement holds for local Selmer membership by summing local transfers.

Yet for every entry, of either parity of dimension, there is the exact equality
$$
                       R(B_{j,t_0}/k_0)=a_{j,\varnothing}(b).       \tag{3}
$$
On $A_5$ the restriction of $\rho_5$ to $A_4$ contains each of the nontrivial characters of $A_4/V_4$ once. Its trace on the identity, three double transpositions and eight 3-cycles is respectively $5,1,-1$. Indeed a double transposition normalizes two Sylow-five groups by counting the five involutions in each dihedral normalizer. The inner product with either nontrivial character is $(5+3+4)/12=1$. Since induction of that character has dimension five, it equals $\rho_5|_{A_5}$. Tensoring, Frobenius reciprocity and the semilinear descent calculation above give (3). Thus every other contribution to the large bound in §1, including the extra $2^n-1$ copies from this tensor itself, is discarded by descent. The remaining multiplicity is forced to be at least one by a suitable parity switch for an odd-dimensional entry. Its actual size could be larger.

This descent is integral. Under induction from $P$ the map to induction from $D_0$ averages over $Q$ on each fibre, with denominator $4^n$. It preserves constants on reduction. The smaller target is absolutely irreducible over $D=\mathbf Q_3(\mu_3)$. Accordingly the rank-one obstruction of §2 also applies to outputs from a direct sum of pairwise distinct absolutely irreducible sources here, even when separate constituents were only rationally defined and the sum alone was known to be integral. After this averaging only the single source isomorphic to the smaller target can contribute. This applies to actual equivariant coefficient maps satisfying the constant hypotheses. It does not impose a rank-one assertion on arbitrary group cohomology classes inflated from the auxiliary group.

## 4. A signed obstruction including inflated classes

Here is a general extension of the computation in §2. It does not assume that the auxiliary field is disjoint. Let $\Gamma$ be a finite positive group and $c$ a negative element normalizing it, with $c^2\in\Gamma$. Write $\iota(g)=cgc^{-1}$. Let $U$ be a signed unitary representation over $D$ with an integral stable Hermitian lattice (also denoted by $U$). Assume $\bar U$ contains a fixed vector $e$ of unit norm fixed also by $c$, as for the constant vector above. Consider a direct sum $V=\bigoplus_r V_r$ of pairwise inequivalent absolutely irreducible $\Gamma$-representations, each individually signed and unitary under $c$. For any equivariant linear outputs $A_i:V\to U_D$, put
$$
 B(x,y)=\langle x,c y\rangle_U.
$$
This is bilinear with $B(gx,\iota(g)y)=B(x,y)$. Each $V_r$ has its own nondegenerate such form $B_r$. By Schur every pullback $B(A_i x,A_l y)$ is a sum of multiples of the $B_r$, with no cross terms. In particular
$$
 B(A_i x,A_l y)=B(A_l x,A_i y).                                   \tag{4}
$$
Indeed $B(y,c^{-2}x)=B(x,y)$ by antiunitarity, and the same for $B_r$. To exchange the output indices in this argument we use $c^2\in\Gamma$, so the maps commute with $c^2$. This proof does not require integrality of individual components or even equivariance of the maps under $c$ itself.

If $A_i(v_j)$ are integral reducing to $C_{ij}e$, then (4) immediately implies $\operatorname{rank}C\le1$ for the full sum. For classes modulo coboundaries, suppose instead that elements $v_g$ for $g\in\Gamma$ give integral outputs with reductions
$$
 f_i(g)=e\alpha_i(g)+(g-1)b_i,\qquad b_i\in\bar U,
 \quad\alpha_i\in\operatorname{Hom}(\Gamma,\mathbf F_3).
$$
Use (4) with $x=v_g$ and $y=\iota(g)v_{\iota(h)}$. The resulting equality of cup cochains, on passing to cohomology, gives
$$
 \alpha_i\cup(\alpha_l\circ\iota)=\alpha_l\cup(\alpha_i\circ\iota)
                  \quad\text{in }H^2(\Gamma,\mathbf F_3).              \tag{5}
$$
Here the second coefficient module has action through $\iota$ and $B(e,e)$ cancels. For letters of the same sign under $\iota$, graded commutativity forces $\alpha_i\cup\alpha_l=0$. In particular two independent additive letters cannot be accommodated by merely adjoining their elementary abelian field to a disjoint positive group. If there are commuting elements $g,h$ on which their evaluation matrix is invertible, a coboundary is symmetric on this pair whereas the cup is not. More generally (5) requires the joint quotient pair of independent same-sign letters to lift to the upper unitriangular group of size three over $\mathbf F_3$ within the auxiliary field. This follows by writing the upper right entry equation $dz=-\alpha_i\cup\alpha_l$. It does not forbid a nonabelian extension containing that lift.

A caveat concerns scope. Equation (5) uses a common family $v_g$, as would occur in an attempt to supply several outputs from one surviving direction per distinct signed system. A proof allowing more surviving directions on some constituent need not satisfy (4). Nor does the argument impose vanishing for opposite signs.

### A multiplicity obstruction even after inflating to a nonabelian group

Assume further that $\bar U=\mathbf F_3 e\oplus W$ is the transitive permutation module with $W=e^\perp$, and that $m\ge2$ independent letters $\alpha_i$ all have the same sign $\varepsilon$ under $\iota$. Then a necessary condition for the outputs in §4 is
$$
                   [W:\mathbf1]_{\rm composition}\ \ge\ m+2.         \tag{6}
$$
The count here is of Jordan–Hölder factors, not invariants. Subtracting fixed vectors, take all $b_i\in W$. Define the matrix coefficients
$$
  C_{il}(g)=B(b_i,\iota(g)b_l)-B(b_l,\iota(g)b_i).
$$
Apply (4) to $v_g,v_{\iota(h)}$ and use the orthogonality of $W$ and $e$ in both slots. The terms containing two coboundaries sum to $C_{il}(g^{-1}h)-C_{il}(g^{-1})-C_{il}(h)+C_{il}(1)$. Replacing $g$ by its inverse gives
$$
 C_{il}(gh)-C_{il}(g)-C_{il}(h)+C_{il}(1)
    =\varepsilon B(e,e)\big(\alpha_i(g)\alpha_l(h)-\alpha_l(g)\alpha_i(h)\big).
$$
Extend $C_{il}$ linearly to $\mathbf F_3[\Gamma]$. The displayed formula shows that it kills the cube of the augmentation ideal $I$, since the right side is biadditive.

Choose an idempotent $p$ of augmentation one annihilating every nontrivial simple module. Such an element exists by taking the trivial block projection in the semisimple quotient by the Jacobson radical and lifting. Equivalently take any lift and a sufficiently large factorial power, which is idempotent in the finite ring. On the module $W$ twisted through $\iota$, $p$ has image dimension $t=[W:\mathbf1]$, by applying $p$ to a composition series. Moreover $D_g=p(g-1)p$ acts on that image by strictly upper triangular matrices in a common basis, since it induces zero on every successive one-dimensional quotient.

Since $p-1\in I$, we have $C_{il}(D_gD_h)=C_{il}((g-1)(h-1))$. Each $C_{il}$ is a functional of the matrix on $W$ with twisted action and hence of the matrix on $pW$ for arguments in $p\mathbf F_3[\Gamma]p$. The $\binom m2$ alternating forms obtained in this way are independent by independence of the letters. The products of the triangular matrices lie in the space with only entries at least two positions above the diagonal, of dimension $\binom{t-1}2$ for $t\ge2$. Thus $t\ge m+1$. Equality would make the products span that whole space, with all its functionals alternating in $g,h$. The $(1,3)$ entry would then be a nonzero alternating function of rank one, since it is $(D_g)_{12}(D_h)_{23}$. A rank-one product vanishing on the diagonal cannot be nonzero and alternating, a contradiction. This proves (6).

### A denominator-one restriction for graph maps

There is a separate obstruction without the signed simplicity assumptions. Suppose $U$ has the same permutation reduction, $A\in\operatorname{End}_{\mathcal O[\Gamma]}U$ and the integral outputs $x_g,y_g$ satisfy $A x_g=\lambda y_g$. Suppose they reduce to $e\alpha(g)+(g-1)b$ and $e\beta(g)+(g-1)b'$ with $\alpha\ne0$. Then $\beta$ is proportional to $\alpha$ even if the letters are inflated. In fact $\bar A$ preserves both the unique invariant line and its augmentation complement. Reducing $A x_g$ shows that $\bar A e=0$ and that $\bar A b$ is invariant. With $b\in W$ this gives $\bar A b=0$. Choose an integral lift $F$ of normalized augmentation. Then $w=FA/\lambda$ is integral and
$$
          w(g-1)b=\big(F(g-1)/\lambda\big)A b\equiv0\pmod\lambda
$$
on any integral lift of $b$, since $F(g-1)/\lambda$ is integral. Applying $F$ to $y_g$ now gives $\beta(g)=\bar w(e)\alpha(g)$. Higher denominators do not follow by iteration because intermediate outputs need not be integral with the same cohomological form.

### Solvable normal subgroups and exact arithmetic descent

Let $P\subset\Gamma$ be a Sylow three-subgroup, and let $\bar U=\mathbf F_3[\Gamma/P]$. If $\Gamma$ is three-solvable, meaning it admits a subnormal series with factors three-groups or groups of order prime to three, then $[W:\mathbf1]=0$. Indeed a normal three-subgroup lies in every conjugate of $P$, so one can pass to the quotient. For a normal subgroup $N$ of order prime to three, exact averaging preserves every trivial composition factor and takes $\bar U$ to $\mathbf F_3[\Gamma/NP]$. Induct on the group order. At each nontrivial stage one of the largest normal subgroups of these two types is nontrivial, as seen from a minimal normal subgroup.

More generally, **each of the independent letters in (6) must vanish on every normal three-solvable subgroup $R$ of $\Gamma$**. On restriction to $R$, the permutation module, including its twist through $\iota$ if $R$ is characteristic, is a sum of Sylow coset permutation modules by normality. Thus it splits as a trivial module plus one having no trivial composition factor. The twisted assertion also holds for arbitrary normal $R$ by applying this to $\iota(R)$. Take an augmentation-one idempotent in $\mathbf F_3[R]$ as in (6). It acts as projection to the trivial summands, so $(r-1)p$ acts by zero for all $r\in R$. But
$$
  0=C_{il}((r-1)p(g-1))=C_{il}((r-1)(g-1))
$$
for all $g\in\Gamma$ by the augmentation cube identity. The wedge formula and independence give the assertion. In particular a direct product of an arbitrary separate auxiliary group with a solvable group supplying the letters cannot evade this obstruction.

There is a second, arithmetic reduction in the three-solvable case. Assume $c$ normalizes $\Gamma,P$, $c^2\in P$, and $\theta:P\to\mu_3$ is inverted by $c$. There is a $c$-stable $P\subseteq H_0\subseteq\Gamma$ and extension $\widehat\theta:H_0\to\mu_3$, inverted by $c$, such that $\operatorname{Ind}_{H_0}^\Gamma\widehat\theta$ is absolutely irreducible. Here is a direct proof.

1. For a nontrivial characteristic normal subgroup of order prime to three, inflate the induction conclusion for the quotient. The Sylow embeds in this quotient.
2. Otherwise use $N=O_3(\Gamma)\ne1$ and $\delta=\theta|_N$. Its stabilizer $\Gamma_1$ contains $P$ and is stable under $c$. If proper, apply induction there. On $N$ the resulting irreducible acts by $\delta$. Inducing to $\Gamma$ is irreducible since the translates have distinct $N$-characters, each affording an irreducible space under its stabilizer.
3. If $\Gamma_1=\Gamma$ then $\delta$ extends to a $\mu_3$-character of $\Gamma$ inverted by $c$. Indeed corestrict $\theta$ from $P$ and raise to the inverse of $[\Gamma:P]$ modulo three. Its restriction is $\delta$ by the coset formula and invariance. Divide $\theta$ by this extension, descend to $\Gamma/N$, apply induction, then inflate and multiply back. The trivial group starts the induction.

In the signed Galois situation of §1 with positive group $\Gamma$ this descends the scalar to the fixed field of $\langle H_0,c\rangle$. Its index in the original working field is prime to three. First-mark genuineness is equivalent there by transfer. By Frobenius reciprocity the descended rank $R$ is exactly one positive irreducible multiplicity over the Eisenstein field. This is a reduction to a single unknown integer, which may exceed one.

## 5. What is missing

For even $d_j$ equation (1) gives no forced change. More importantly, C23 §§1–4 (earlier note `result.md`) needs rank and concentration on the same terminal assignment. Its concentrated span has rank at most $m_i+1$ for multiplicity $m_i$. A bound exceeding that size and concentration into that span cannot hold simultaneously. Switches over the larger field $k$ need not descend to $K$, and §1 does not control their effect. Switches from $K$ preserve the indicated parities but have no proven capacity to attain the required integral Schur conditions over $k$. The exact descent in §3 explains the loss. None of these obstructions excludes a construction using several genuinely surviving directions or a different arithmetic source of the letters. There is no general termination conclusion here.


## 6. Elimination of all auxiliary groups built from three-solvable groups and $A_5$

The obstruction can be carried further. Suppose $\Gamma$ has no nonabelian simple composition factor of order divisible by three other than $A_5$. Take $P$ a Sylow three-subgroup, $c$ normalizing $\Gamma,P$ with $c^2\in P$, and $\theta:P\to\mu_3$ inverted by $c$. Use $U=\operatorname{Ind}_P^\Gamma\theta$ with its standard monomial lattice. Then **the simultaneous output equations in §4 for two or more independent homomorphisms are impossible** under the stated assumption of one source per distinct absolutely irreducible signed representation. Here one may take the letters to have the same sign. All groups constructed from three-solvable groups and copies of $A_5$, including permutation actions on arbitrarily many such factors, are covered.

For the induction, it is convenient to allow arbitrary individual vectors $v_g$ as in §4. The argument uses only the congruences of the integral sums, and does not require them to come from integral individual maps or an integral cocycle on each rational constituent. The property of the group is inherited by subgroups and quotients, since all proper subgroups of $A_5$ are solvable. If $\Gamma$ has a nontrivial characteristic subgroup of order prime to three, average over it and inflate from the quotient, passing to the invariant part of the sources. This is exactly projection on the submodule induced from $NP$, with the character trivial on $N$, integral since $[NP:P]$ is a unit. The letters factor through the quotient. A similar argument removes $O_3(\Gamma)$, as follows.

For $N=O_3(\Gamma)\ne1$, the proof using $(r-1)p$ in §4 shows that each letter kills $N$. Take the stabilizer $\Gamma_1$ of $\theta|_N$. If proper, project integrally onto the cosets of $\Gamma_1/P$ in $\Gamma/P$. This target is scalar of character $\theta|_N$ on $N$. Only the corresponding isotypic component of each source can contribute. A nonzero such component is absolutely irreducible under $\Gamma_1$ by Clifford theory. Indeed its distinct translates sum directly to the original irreducible, and any proper submodule would give a proper submodule upstairs by the same direct sum. Distinct original sources therefore remain distinct. The component is signed, since $c$ inverts $\theta$ and acts semilinearly. The letters stay independent on $\Gamma_1$, which contains $P$. Now apply induction. When $\Gamma_1=\Gamma$, divide the target and contributing sources by the character extending $\theta|_N$ obtained by corestriction in §4. This character is inverted by $c$ and trivial on reduction. Everything descends to $\Gamma/N$ with the same signed hypotheses. Taking one lift for each element of the smaller group suffices for the output equations.

We may therefore use a nontrivial $c$-stable normal subgroup
$$
                            N=\prod_{a=1}^r N_a,\qquad N_a\simeq A_5 .
$$
For instance take the socle, the product of the minimal normal subgroups, after the two normal radicals have disappeared. Put $P_a=P\cap N_a$, so $P\cap N=\prod_a P_a$ with each $P_a$ cyclic of order three. Write $I$ for the indices with $\theta_a=\theta|_{P_a}\ne1$. This set is preserved by $P,c$. Let $\Gamma_0$ be its stabilizer in $\Gamma$. The letters vanish on $N$ since it is perfect. Restriction to $\Gamma_0$ preserves their independence, by the Sylow test.

For every $a\in I$ choose a point stabilizer $D_a=A_4$ containing $P_a$. There are two choices per active factor. The action of $P$ on the set of all choices has a fixed tuple because $2^{|I|}$ is a three-adic unit. For inactive factors put $D_a=N_a$. Write $D_0=\prod D_a$. Extend $\theta_a$ uniquely to $D_a$ via its quotient by the normal Klein group on the active factors and trivially on the others. The product $\delta_0$ is $P$-invariant by uniqueness. It combines with $\theta$ to a character $\theta'$ of $D_0P$. First project the original target onto the cosets $\Gamma_0/P$, then average over the fibres of $\Gamma_0/P\to\Gamma_0/(D_0P)$ using $\theta'$. This gives the integral target
$$
             U'=\operatorname{Ind}_{D_0P}^{\Gamma_0}\theta'
$$
and preserves the constant vector on reduction. The choices of $D_a$ need not be $c$-stable.

Restricted to $N$, the target $U'$ has only the type
$$
                       V=\bigotimes_{a\in I}\rho_{5,a},
$$
with trivial factors elsewhere, by §3 and the support stabilizer condition. The stabilizer of this type in $\Gamma$ is precisely $\Gamma_0$. As in the Clifford argument above, taking this isotypic component of each contributing source leaves absolutely irreducible, pairwise distinct representations of $\Gamma_0$. These are signed because the type is rational and $c$ preserves $I$.

### The integral tensor factor

Use the lattice $L_a=\operatorname{Ind}_{D_a}^{N_a}\delta_a$ for each active factor with the standard Hermitian form. Its rational representation extends to $S_5=\operatorname{Aut}(A_5)$ by the deleted six-letter representation. To see the asserted automorphism group, automorphisms act on the five Sylow-two subgroups of $A_5$. The kernel is trivial because the action of $A_5$ on these subgroups is faithful and intertwines the automorphisms. Conjugation by $S_5$ already gives all five-letter permutations.

This extension preserves $L_a$ integrally. Take an odd transposition fixing the point stabilized by $D_a$. It normalizes $D_a$ and inverts $\delta_a$ on its cyclic quotient. In the induced basis its intertwining matrix has zero diagonal since the two characters differ. Off the diagonal its entries are all multiples of a common scalar by cube roots of unity, by double transitivity and monomiality. This matrix is unitary for the standard induced form because the space of invariant Hermitian forms is one-dimensional and the odd transposition is an involution, hence its positive multiplier on the complex induced model is one. Equivalently perform this calculation first on the complex algebraic induced representation and transport the identities. There are four entries in each row off the diagonal, so the common scalar has norm $1/4$ and is a three-adic unit. The odd transposition and its inverse thus preserve the lattice. On reduction it acts on the invariant line by $1$ or $-1$. Choose the sign of extension to act by $1$. These choices can be made in a single standard model by identifying every active pair $(D_a,\delta_a)$ with one fixed pair via $S_5$. All the transports preserve the augmentation and constants on reduction. Specifically the maps commute with the normal $A_5$ up to conjugation, so they preserve the fixed line and the unique invariant functional normalized to take value one on the fixed vector.

Consequently $L=\bigotimes_{a\in I} L_a$ realizes a unitary extension $\widetilde V$ to $\Gamma_0$ via its conjugation on the active simple factors, using this $S_5$ model and permutation of factors. The rational representation is defined over $\mathbf Q$, so it extends also to the signed group using the automorphism of $N$ induced by $c$ and conjugation of coefficients. This is antiunitary since the induced form is a scalar multiple of a rational invariant positive form. Only integral stability under $\Gamma_0$ is needed below.

Let $v$ be the tensor of the distinguished coset basis vectors, so its line is the unique $\delta_0$-line on $D_0$. Uniqueness follows by Frobenius reciprocity and irreducibility of $\operatorname{Ind}_{D_0}^{N}\delta_0$. Thus $P$ acts on this line by a character $\delta$ extending the restriction to $P\cap N$. Its values lie in $\mu_3$ since $D=\mathbf Q_3(\mu_3)$ contains no higher three-power roots of unity. Importantly, $\delta(cpc^{-1})=\delta(p)^{-1}$ even when $c$ moves the chosen $A_4$'s. For each cycle of $p$ on the active factors, choose a representative $a$ and length $l$. The contribution to the scalar is the eigenvalue of the return automorphism induced by $p^l$ on the distinguished line in $L_a$, as is seen by multiplying the basis scalars around that cycle. The automorphism has three-power order and normalizes $P_a$, so in $S_5$ it is given by a unique element $z\in P_a$. Its eigenvalue is $\theta_a(z)$, independent of which $A_4$ was chosen. Conjugating by $c$ sends cycles to cycles and these character values to their inverses. This proves the assertion.

Write $\overline\Gamma=\Gamma_0/N$, $\overline P=PN/N$ and $\psi=\theta/\delta$ on $\overline P$. Then there is an integral $\Gamma_0$-isomorphism
$$
             U'\simeq L\otimes_{\mathcal O}
                          \operatorname{Ind}_{\overline P}^{\overline\Gamma}\psi .
$$
Indeed the distinguished coset vector on the left maps to $v$ tensored with the distinguished quotient coset vector. Their eigencharacters on $D_0P$ coincide. The translates over each outer coset give a basis because the $N$-orbit of $v$ contains a basis up to units, and the chosen extension acts integrally by automorphisms. On reduction this map carries the constant vector to the tensor of the two constants, since the action preserves the constant in the first factor.

Each surviving simple source is rationally $\widetilde V\otimes X_r$, where $X_r$ is its $N$-multiplicity space with the quotient action. These are pairwise distinct, absolutely irreducible and signed on the quotient. The semilinear action on the multiplicity space is given by conjugating maps by the two semilinear actions. Its invariant form is the usual one on a Hom space by trace, or by factoring the nondegenerate invariant Hermitian form through the fixed form on $V$. All equivariant output maps now have the form $1\otimes\Phi_{i,r}$ by Schur. Apply an integral functional on $L$ lifting normalized augmentation to the vectors in the sources and to the integral sums in the target. On reduction this functional is invariant under $\Gamma_0$ and takes the constant to one. Hence for each chosen lift of an element of $\overline\Gamma$ the resulting outputs are integral and satisfy the same equations with the descended letters, quotient group and character $\psi$. These letters are independent, and $\psi$ is inverted by $c$. The strictly smaller quotient contradicts induction. The empty support case uses $L=\mathcal O$ and the same proof.

This excludes the single-direction construction even when the auxiliary group contains all the Heisenberg data from (5), under the composition-factor restriction here. It says nothing against larger systems with additional genuinely independent surviving directions. In particular it is an obstruction to a proposed realization of repeated letters, not an obstruction to a rational point.


### Unsigned version for one absolutely irreducible source

The conclusion of §6 also holds for a single absolutely irreducible positive source with no negative element or sign condition at all. The only use of signed Schur symmetry needed in its induction was the assertion that all letters vanish on $O_3(\Gamma)$. For one source this has a shorter proof. If $g\in O_3(\Gamma)$, it acts trivially on $\bar U$ since it lies in the core of $P$. For every $h\in\Gamma$ the two columns of the Hermitian Gram matrix indexed by $(g,g)$ and $(g,h)$ reduce to
$$
                 N\alpha(g)\otimes\alpha(g),\qquad
                 N\alpha(g)\otimes\alpha(h),
$$
where $N=[\Gamma:P]$ and $\alpha(g)=(\alpha_i(g))_i$. The terms involving $(h-1)b_i$ vanish by orthogonality to $e$. These columns have rank at most one by Schur exactly as in §2. Thus if $\alpha(g)\ne0$, all $\alpha(h)$ are proportional, contradicting independence. One can now omit all references to $c$ in the remainder of the induction. A lone source remains a lone source through every Clifford projection and tensor reduction.

The result also covers an original target induced from an arbitrary subgroup of index prime to three. Embed that target into induction from a Sylow three-subgroup of the given subgroup by repeating each coset coordinate with its monomial weights. This embedding is integral and sends the original constant to the new constant on reduction, so the same output congruences hold.


## 7. A positive two-twist criterion using the trace kernel

The following uses the length idea in VIII §15 (earlier note `8.tex#L7505`) at the fixed prime three, with a different pairing argument. It avoids the large-prime, residual-image and old torsion hypotheses of the contact theorem. It provides a sufficient test, not a way to guarantee that the test passes.

Let $H$ be a number field with $\mu_3\not\subset H$, $K=H(\mu_3)$, and $E/H$ a principally polarized signed Eisenstein abelian variety as in §1, with the deck action preserving the polarization. Write $\lambda=\sigma-\sigma^2$ and $M=E[\lambda]$. Choose $d\in H^\times$ noncubic and $L=K(\sqrt[3]d)$. Use the trace kernel
$$
  A=\ker(\operatorname{Res}_{L/K} E_L\longrightarrow E_K),
 \qquad \pi=\tau-\tau^2,\quad \pi^2=-3,
$$
where $\tau$ is cyclic shift on the three coordinates. Over $H$ this comes from the trace kernel for $H(\sqrt[3]d)/H$, with the negative involution $c$ interchanging the two nonidentity embeddings. In particular $c\pi c^{-1}=-\pi$. The map $A[\pi]\simeq E[3]$ is by diagonal coordinates. Let
$$
 j:M\longrightarrow E[3]\simeq A[\pi]
$$
be inclusion. Given $\eta\in H^1(K,M)$, test $j_*\eta$ in the actual $\pi$-Selmer group of $A/K$.

Assume the stated three-primary finiteness for $A/K$ as in VII (earlier note `7.tex#L155`). Put
$$
 b_n=\ell_{\mathbf Z_3}\operatorname{Sel}_{\pi^n}(A/K)
                       -\ell_{\mathbf Z_3} A(K)[\pi^n],\qquad h=b_2-b_1 .
$$
Suppose the following hold.

1. $j_*\eta$ is in the image of $\pi:\operatorname{Sel}_{\pi^2}(A/K)\to\operatorname{Sel}_{\pi}(A/K)$.
2. $h\le1$.
3. At some good place $w\nmid3$ of $K$ one has $3\nmid v_w(d)$, $\eta_w=0$, and Frobenius on $E[3]$ is a nonidentity scalar $\sigma^{\pm1}$.

Then **one of the two scalar twists $E_d,E_{1/d}$ over $K$ realizes $\eta$ by an actual first Kummer**. If several marks satisfy the same conditions then the same twist works for them all. When $\eta$ comes from $H$, transfer also gives genuineness over $H$ since the Weil–Châtelet obstruction is killed by three.

### The parity forcing

Let $T=\Sha(A/K)[3^\infty]$ and let $c_A$ denote the free Eisenstein rank of $A(K)$ for the shift action. The Kummer sequence gives
$$
 b_n=n c_A+\ell_{\mathbf Z_3}T[\pi^n],\qquad
 h=c_A+\#\{\text{elementary }\pi\text{-lengths of }T\text{ at least two}\}.
$$
The polarization $p_A$ induced from the Weil restriction of the principal polarization has kernel precisely the diagonal $E[3]=A[\pi]$. Indeed the perpendicular of the kernel of sum in the threefold product is the diagonal, by duality for the sum map. It follows that $p_A$ factors through $\pi$ followed by an isomorphism over $K$. Thus the alternating Cassels–Tate pairing pulled back by $p_A$ on $T$ has radical $T[\pi]$. On $T/T[\pi]$ it is perfect, $c$-invariant and $\pi$ is skew-adjoint.

Each elementary $\pi$-length on this quotient occurs with even multiplicity. To see this write $D=T/T[\pi]$. On
$$
       D[\pi^a]\big/\big(D[\pi^{a-1}]+\pi D[\pi^{a+1}]\big)
$$
the form $(x,y)\mapsto\langle\pi^{a-1}x,y\rangle$ is perfect. Indeed $(D[\pi^a])^\perp=\pi^aD$ by adjunction, giving exactly the displayed radical before passage to the quotient. For odd $a$ this form is alternating. For even $a$ it is symmetric and $c$ reverses its sign, so the two eigenspaces pair perfectly. Both cases give even dimension. Passing from $T$ to $D$ subtracts one from each nonzero length. Consequently every length of $T$ at least two occurs with even multiplicity. This is stronger than just an even-length restriction in the unsigned situation.

It follows that $h\equiv c_A\bmod2$, and $h\le1$ forces $h=c_A$ and $\pi T=0$. Every class in item 1 is therefore a genuine first Kummer on $A$, since its Weil–Châtelet image belongs to $T[\pi]\cap\pi T$.

### Returning to one scalar twist without losing the first mark

Over $L$ take coordinates on $A$ with $x_0+x_1+x_2=0$ and $\tau x=(x_1,x_2,x_0)$. The two subvarieties
$$
 \iota_\pm(P)=(P,\sigma^{\pm1}P,\sigma^{\mp1}P)
$$
descend over $K$ as the two cubic twists $E_\pm=E_{d^{\pm1}}$, interchanged if the opposite Kummer convention is used. They also descend over $H$ since $c$ reverses both the shift and the deck. The maps
$$
        a_+(x)=x_1-\sigma^2x_0,\qquad a_-(x)=\sigma x_0-x_1
$$
land in the respective twists, as $a_\pm\tau=\sigma^{\pm1}a_\pm$. Their kernels are exactly $\iota_\mp E_\mp$ and $a_\pm\iota_\pm=\lambda$. Thus $c_A$ is the sum of the two Eisenstein ranks over $K$. In terms of family 387 these are half the ordinary number-field orders at one, or the corresponding individual summand dimensions. At least one twist has rank zero. Call it $E_-$, changing notation as needed.

For $z\in A(K)$ with first Kummer $j_*\eta$, $a_-(z)$ is in $\lambda E_-(K)$. Indeed $a_-$ kills $j(M)$ and intertwines the two isogenies up to sign. All three-primary torsion of $E_-(K)$ is killed by $\lambda$, since the inertia at $w$ acts by a primitive deck scalar on the good untwisted three-primary torsion. As the rank is zero, $a_-(z)$ has order prime to three. After multiplying $z$ by an integer congruent to one modulo three and killing this prime-to-three order we may assume $z=\iota_+(P)$ for $P\in E_+(K)$. With the appropriate sign of $P$ the equation becomes
$$
       j_*(\eta-\kappa_+(P))=0.
$$
The possible discrepancy is exactly a boundary $\delta_0(q)$ for $q\in M(K)$ under the untwisted sequence $0\to M\to E[3]\xrightarrow{\lambda}M\to0$. At $w$ it is unramified and nonzero if $q\ne0$. Indeed Frobenius fixes $M$ and on a lift of $q$ its difference equals a unit times $q$ by the scalar condition. The first local Kummer image of $E_+$ intersects unramified cohomology trivially there. The open formal group is pro-residue-characteristic, so local first Kummers come from three-primary torsion. This torsion lies in $M$ by scalar inertia. Dividing a nonzero such point by $\lambda$ gives nonzero inertia reading, again a unit times the point. Since $\eta_w=0$, no nonzero discrepancy is possible. This proves the assertion, including the common choice of sign.

The place in item 3 is available before choosing $d$. For the surface take $E=J_u$ where $u$ is ramified at one fresh good split place of the untwisted data, with valuation prime to three there. This can be included while preserving an initial first Selmer mark by the ray-class correction of §1 at a split prime of the line field, choosing the initial support prime split there too. On the finite joint field of $E[3]$, $\mu_3$ and the line data, an inertia generator has trivial line action and acts by $\sigma^{\pm1}$ on $E[3]$. Choose a fresh good prime with that Frobenius class by Chebotarev. It splits in $K/H$, the line mark is zero there and the scalar condition holds. The condition on the valuation of $d$ is now an ordinary local prescription.

### Scope of the test

More generally it suffices that a known lower bound $r$ for $c_A$ satisfy $h-r\le1$, and that one reciprocal twist have rank zero. The same proof then applies, since $h-c_A$ is nonnegative and even. One may deduce that the other twist has rank zero when $r=h$ is already supplied on a specified twist, or when its parity and the bound on $c_A$ force this. A useful warning is that when $d$ is a cube at all old places and all additional ramification is good, the two rank parities agree by C23 §7, since their new support is the same. Then $h\le1$ would imply $c_A=0$. Their parities can differ for odd dimension by allowing one good inert prime of the original variety where the valuation of $u$ cancels in exactly one of $ud,u/d$, keeping the remaining old local data matched. This last parity variation alone supplies neither item 1 nor item 2.

The criterion is on the full integral lattice and needs no decomposition of $E$ up to isogeny. Its small bound can be too strong when a mark forces positive rank on a repeated simple factor, since that rank is counted with its multiplicity in $c_A$. I do not have a construction attaining the required lift and upper bound on $h$ uniformly. In particular this test does not prove general termination.


## 8. Two generators and primitive residual actions

Continue with the gauge at $w$ in §7. Write $D=\sigma-\sigma^2$ acting diagonally on $A$, so $D^2=\pi^2=-3$ and $D$ is skew-adjoint for the trace polarization. In this section use
$$
 S_n(B)=\operatorname{im}\big(\operatorname{Sel}_{\varpi^n}(B/K)
         \to\operatorname{Sel}_{\varpi}(B/K)\big)
                  /\{\text{first torsion Kummers}\},
$$
where $\varpi=\pi$ for $A$ and $\lambda$ for either endpoint $E_\pm$. These are images under multiplication by $\varpi^{n-1}$. Write $W(B)$ for genuine first Kummers modulo torsion, $r_\pm=\dim W(E_\pm)$, and
$$
   h_n=\dim S_n(A),\qquad d_n=\operatorname{rank}(D\mid S_n(A)).
$$
Thus $h_2=h$ in §7. Assume the stated three-primary finiteness for the varieties used. For all $n\ge2$,
$$
 d_n\le \dim S_n(E_\pm)\le h_n-d_n,\qquad
 \dim S_n(E_\pm)-r_\pm\in2\mathbf Z_{\ge0}.                         \tag{7}
$$
Moreover $D S_n(A)$ lies in **both** images of the two injective diagonal maps $j:S_n(E_\pm)\to S_n(A)$. If $h_n=2$ and $d_n=1$, both ranks are one, all the displayed spaces consist of genuine Kummers modulo torsion, and the same nonzero line is obtained from both endpoints. In particular any $\eta$ with $j_*\eta$ in this line modulo torsion and $\eta_w=0$ is genuine on **both** twists. The gauge is what removes the possible kernel in this last assertion.

For the proof, at $w$ the inertia of the trace action on $A$ is generated by $\tau$ on the untwisted torsion. Thus $A(K)[3^\infty]\subset A[\pi](K)=E[3](K)=M(K)$, with equality using the diagonal inclusion. The last equality uses the scalar Frobenius. This identifies all first torsion Kummers on $A$ with the images of the endpoint first torsion Kummers, up to sign, via $\iota_\pm$. Their images are killed by $D$. If an endpoint class maps to a torsion Kummer, subtract the matching endpoint torsion Kummer. Its difference belongs to $\ker j_*$. This is an untwisted boundary and is locally Kummer at $w$, forcing it to vanish by §7. Thus both maps are injective modulo torsion. All these maps respect the higher images since they intertwine the isogenies up to sign.

On $A[\pi]=E[3]$, both $a_\pm$ induce $-\lambda:E[3]\to M$. Indeed the formulas on a diagonal $y$ give $(1-\sigma^2)y$ and $(\sigma-1)y$, both equal to $-\lambda y$ on $E[3]$. Thus $D S_n(A)$ lies in the two diagonal images, and these images are killed by $D$. This proves the inequalities. On the principally polarized endpoints every elementary $\lambda$-length on finite Sha has even multiplicity by the argument of §7 applied directly to their full Sha. This proves the parity in (7). If $h_n=2$ and $d_n=1$, each endpoint space has dimension one, so each equals its genuine space by parity. Their ranks sum to $h_n$, hence $S_n(A)=W(A)$ as well. A class $j_*\eta$ in the common line modulo torsion can be represented by endpoint Kummers on both sides, absorbing the torsion separately. The possible untwisted boundary discrepancy is zero since $\eta_w=0$.

More generally let $b_\pm$ be independently known lower bounds for the endpoint ranks. If $h_n-d_n-b_\pm\le1$ for a chosen endpoint, then every class in its $S_n$ is genuine, by (7). In particular this can realize several independent marks on one twist when the common image has dimension greater than one and there is an adequate lower bound. The parity alone only supplies $r_\pm\ge1$ if $h_n=2d_n$ and $d_n$ is odd.

### What the primitive $D$ action detects

On a finite primitive space $S_e(A)/S_{e+1}(A)$ with $e\ge2$, the operator $D$ is square-zero on reduction and interchanges the two $c$-signs. It is skew-adjoint for the primitive form of §7 at length $e-1$ on $T/T[\pi]$. Here one uses the natural identification of the primitive space with the first image of the length-$e$ summands modulo the longer ones. Multiplication by $\pi^{e-1}$ can exchange the sign labels but preserves the assertions below.

* If $e$ is even, the form is alternating and $c$ preserves it. Both sign spaces are symplectic. The two off-diagonal ranks of $D$ are equal by adjunction.
* If $e$ is odd, the form is symmetric and $c$ reverses it. Identifying either sign with the dual of the other, each off-diagonal block of $D$ is alternating, so each of its two ranks is even.

In either case a primitive two-dimensional finite piece has $D=0$. In the even case its whole dimension must be on a single sign, and in the odd case each alternating block has size one. The general primitive restrictions do not immediately apply to $D$ on $S_n$ as a whole, since that action can have entries between different lengths.

For the free point lattice $L=A(K)_{\rm free}\otimes\mathbf Z_3$ write $L_\pm=L\cap\ker(D\mp\pi)$, and let $s$ be the rank of $D$ on $L/\pi L=W(A)$. Then
$$
 s=\dim_{\mathbf F_3}L/(L_++L_-)\le\min(r_+,r_-).
$$
Indeed $\pi L$ lies in $L_++L_-$ by applying $D\pm\pi$ and dividing by two. Also $Dx\in\pi L$ if and only if $(x\pm Dx/\pi)/2$ both lie in the lattice, giving the claimed equality. The maps to either $L_\pm/\pi L_\pm$ by $D\pm\pi$ (with the corresponding sign) give injections from the quotient since $L_\pm$ is saturated. On $\ker\bar D/\operatorname{im}\bar D$ the involution $J$ given by $x\mapsto Dx/\pi$ on lifts has eigenspaces of dimensions $r_+-s,r_--s$. It is well defined since changing a lift adds an image of $D$ and $D^2=\pi^2$. Indeed $\ker\bar D=(L_++L_-)/\pi L$, the images of $L_\pm$ intersect in dimension $s$, and each contains $\operatorname{im}\bar D$ by $D\pm\pi$. Thus a verified rank two for $D$ on the **free** reduction forces at least two actual directions at each endpoint. It is invalid to replace this by rank two on an arbitrary finite-level space without an additional comparison.

### Distinct quadratic characters

If $\epsilon$ is a quadratic character of $H$ independent of the cyclotomic sign, one can test §8 for $E$ and $E^\epsilon$ using the same $d$. Choose the gauge split in the quadratic field as well. If $h_n=2,d_n=1$ on both trace kernels (possibly with different $n$), then each of the two scalar twists has **rank two over the enlarged field** $K(\sqrt{\epsilon})$ in Eisenstein units. Here the notation means the compositum with the quadratic field of $\epsilon$. Indeed the group of order two has integral complementary projectors at three, splitting the point lattice into precisely the two tested lattices. The same projectors retain the two independent genuine Kummer directions on that single twist. More generally the argument works on each character of a multiquadratic extension. It gives the marked conclusion if the corresponding components of the prescribed classes satisfy the individual tests. A pair of independent characters already pulled back from $K$ remains in the trivial component, so this does not settle that case.


## 9. Comparing primitive pairings and a limit with two marked directions

Let $T_\pm=\Sha(E_\pm/K)[3^\infty]$. On $S_n(E_\pm)$ modulo torsion, use the primitive pairing
$$
 q_{\pm,n}(\xi,\xi')=\langle\lambda^{n-1}X,X'\rangle_\pm
$$
where $X,X'\in T_\pm[\lambda^n]$ are the Weil–Châtelet images of lifts. The radical is $S_{n+1}(E_\pm)$ by perfect duality and the primitive computation of §7. Indeed $\lambda^{n-1}$ kills all ambiguity in the first slot, and adjunction handles the second. Define $L_n$ to be the common image of $S_n(A)$ under $a_+$ or $a_-$ on first cohomology, identifying it by $j$ with $D S_n(A)$ up to a common sign. Equivalently one can take actual first classes before discarding torsion. The two projections literally agree there, and they kill first torsion Kummers by the gauge.

On this common image the two primitive pairings satisfy
$$
                  q_{+,n}|_{L_n}=(-1)^n q_{-,n}|_{L_n}.             \tag{8}
$$
Indeed for $a=(a_+,a_-)$ the pullback of the product polarization is $p_A$. On the first two coordinates it has matrix with diagonal $2$ and off-diagonal $1$ because $\sigma^\dagger=\sigma^{-1}$ and $\sigma+\sigma^{-1}=-1$. This is the restriction of the threefold polarization to the trace kernel. For lifts $X,Y\in T[\pi^n]$ on $A$ one has
$$
 0=\langle\pi^{n-1}X,Y\rangle_{p_A}
     =\sum_{\pm}\langle a_\pm\pi^{n-1}X,a_\pm Y\rangle_\pm
     = q_{+,n}(\xi,\xi')+(-1)^{n-1}q_{-,n}(\xi,\xi').
$$
The first equality holds because $T[\pi]$ is the radical. The sign in the last equality comes from $a_-\pi=-\lambda a_-$. In identifying a lift of the first projection one multiplies $a_-X$ and $a_-Y$ both by $(-1)^{n-1}$, leaving their bilinear value unchanged.

In particular, if $h_n=4$, $d_n=2$ then both endpoint first images modulo torsion are two-dimensional and identified by the common classes. At that precise height either both primitive pairings vanish, or both have rank two. Thus a genuine nonzero direction on either side forces **both** classes on each side to continue one layer, including any independent direction for which no point was known. More generally, on a cycle of these comparisons at the same odd $n$, with the same actual two-dimensional labels forming bases throughout, an odd number of edges forces all those pairings to vanish by (8). This is a one-layer conclusion. To iterate it one must still realize the common trace images at the next height.

### A finite model through arbitrarily high fixed precision

The assertion that $h_n=4$, $d_n=2$ forces two true directions on either endpoint is not a consequence of these actions and pairings alone. Here is an abstract finite module model, without any claim of arithmetic realization. Fix $e\ge n\ge2$, put $\mathcal O=\mathbf Z_3[\zeta]$, $\pi=\zeta-\zeta^{-1}$, $R=\mathcal O[D]/(D^2-\pi^2)$, and use
$$
       T=(R/\pi^e)^2,\qquad T_+=T_-=(\mathcal O/\pi^e)^2 .
$$
On the two endpoints the shift is multiplication by $\pi$ and the deck is respectively $\lambda=\pi,-\pi$. Define $a_\pm(u+Dv)=u\pm\pi v$ and $\iota_\pm x=(D\pm\pi)x/2$. They satisfy $a_\pm\iota_\pm=\pm\pi$, the mixed products vanish, and $\sum\iota_\pm a_\pm=D$. The first two projections agree on $T[\pi]$ and the two inclusions agree on endpoint first kernels. There $D$ has rank two and its image equals its kernel.

Use matrices
$$
 (H,S)=
 \begin{cases}
  \big(\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right),I\big),& e\text{ odd},\\
  \big(\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right),
       \operatorname{diag}(1,-1)\big),& e\text{ even}.
 \end{cases}
$$
On the plus endpoint use the perfect alternating pairing
$$
 B(x,y)=\operatorname{Tr}_{\mathbf Q_3(\zeta)/\mathbf Q_3}
                    (\pi^{-e-1}x^tH\overline y)\bmod\mathbf Z_3
$$
and on the minus endpoint use $-B$ in the same shift coordinates. The trace-dual lattice of $\mathcal O$ is $\pi^{-1}\mathcal O$, giving perfection. Alternation follows from $H^t=(-1)^eH$. Take $c$ to act on $T$ by $S$ with conjugation of $\pi,D$ and on the two endpoints by $-S$ with conjugation of $\pi$. Both forms are $c$-invariant since $S^tHS=(-1)^{e+1}H$. The projections anticommute and the inclusions commute with $c$ as in the trace geometry. The pullback pairing on $T$ is
$$
  Q(u+Dv,a+Db)=2B(u,\pi b)+2B(\pi v,a).
$$
It is alternating, invariant under $c$, skew-adjoint for $D$ and $\pi$, and has radical exactly $T[\pi]$. Thus it gives the requisite perfect alternating pairing on $T/T[\pi]$. Its surviving dimensions through level $n$ are $4$ for $T$ and $2$ at each endpoint with no free part. Both independent labels can be in the common image and no nonzero label need be genuine in this model. The arbitrary choice of $e$ allows this phenomenon at any prescribed finite precision. For the opposite-sign case one takes $e$ even.

The model concerns the finite pairing information just used. It does not impose the other arithmetic restrictions of a particular Selmer family. An extra constraint able to prevent such a pair of finite directions, or a source of an actual independent lower bound on the terminal scalar, is still needed.


## 10. A rank-two scalar with no descent to a proper intermediate field

There is a way to remove the particular rank loss of §3. Replace the $S_5$ groups of §1 by $S_6$ and retain the common sign. This forces rank at least two, with **even total parity** if desired, on a single scalar whose class does not descend to a proper intermediate field over the auxiliary base $K$. It works on every odd-dimensional entry with the absolute parity hypothesis of §1 simultaneously. It also gives arbitrary lower bounds on a family without scalar descent for all the odd-dimensional entries with just the relative parity formula. These assertions concern ranks and the initial first Selmer condition. Integral realization of two independent specified classes does not follow from them.

### Choice of the fields

In one positive factor $A_6$ take
$$
 P_i=\langle a_i,b_i\rangle,\quad a_i=(123),\quad b_i=(456),\quad c_i=(12),
$$
and a nonzero character $\theta_i:P_i\to\mu_3$ trivial on $b_i$. For $n$ factors put $P=\prod_iP_i$, $c=(c_i)$, $\theta=\prod_i\theta_i$. Then $c$ inverts $\theta$, and $P$ is a Sylow three-subgroup. With the same sign identification, notation and optional quadratic doubling as §1, let $G^+=A_6^n$, $k=L^{P\rtimes\langle c\rangle}$, so $[k:K]=40^n$. Let $s$ be the scalar obtained from $\theta$ by Kummer descent.

Use one prime $q_{\mathbf t}$ as in §1 for each tuple of inertia types $\mathbf t\in\{0,1,2\}^n$. In each coordinate the local prescriptions are as follows.

* Type $0$ is unramified, with Frobenius a transposition.
* Type $1$ uses roots of $X^3-\varpi$ and three rational letters.
* Type $2$ is the regular action on the six embeddings of the splitting field of $X^3-\varpi$, a tame $S_3$-extension at this inert prime. The inertia generator has two length-three cycles and a reflection has three transpositions, hence negative sign.

At each prime use the same local splitting field in all active factors. At the old places prescribe only the trivial or transposition action as dictated by $\chi$. The same approximation argument works with sextics. Outside the prescribed exceptions the derivative has at most five critical values, the residue fields have size greater than five and the extra denominator prime has characteristic greater than five. At that denominator prime a sextic can have inertia of order divisible by three if unrestricted. To avoid this, choose $-v_*(z)$ divisible by six. For this extra condition one can take $v_*$ over a rational prime completely split in $F$ and allow denominators at **all** primes of $F$ over that prime, choosing the same large exponent $6a$ and unit numerators at each. Here are details. Choose $f$ first by additive approximation, integral outside this set. For the constant $z$, write $z=y/p^{6a}$ for this rational prime $p$. At all finite approximation sites away from $p$ this prescribes a coset for $y$ modulo a fixed integral ideal, possibly depending on $a$. Require in addition $y\equiv1\bmod p\mathcal O_F$. In the Minkowski space the resulting lattice cosets have a common bounded covering radius, while each archimedean approximation box after multiplication by $p^{6a}$ contains a ball of arbitrarily large radius. Thus $y$ can be chosen as required for large $a$. At all the denominator primes one can now rescale by $p^{-a}$, giving separable reduction $X^6-\overline y$, and hence unramified splitting fields there.

Require at further private primes a 6-cycle and a 5-cycle at unramified sites, and an isolated ramified transposition with the other fields split and $E$ unramified. A transitive group on six letters with a 5-cycle is doubly transitive by taking its fixed letter. Conjugates of the transposition then generate $S_6$. As in §1 the isolated inertia gives independent factors. This establishes the field construction, including the absence of other inertia divisible by three. The same ray-class correction gives the base multiplier $b$, and all the assertions about retaining local cube classes, the first Selmer mark and extra split multipliers from $K$ still hold.

### Three simultaneous parity coordinates

Write $X$ for the natural letters, $Y$ for unordered pairs of distinct letters, and $Z$ for ordered pairs of distinct letters. In the following virtual representation formulas use the same symbols for their permutation representations. Put
$$
       V_5=X-1,\qquad V_9=Y-X,\qquad V_{10}=Z-Y-X+1 .
$$
These are actual absolutely irreducible representations on restriction to $A_6$. Indeed $X$ embeds into $Y$ by summing the pairs through a letter, and $Z-Y=\bigwedge^2 X$, so the last representation is $\bigwedge^2 V_5$. For completeness the character values on the even cycle types, with the two 5-cycle classes combined, are
$$
\begin{array}{c|rrrrrr}
             &1&2^2&3&3^2&4\cdot2&5\\ \hline
 \#          &1&45&40&40&90&144\\
 V_5         &5&1&2&-1&-1&0\\
 V_9         &9&1&0&0&1&-1\\
 V_{10}      &10&-2&1&1&0&0.
\end{array}
$$
Each norm is one. The $\theta_i$ multiplicity in each restriction to $P_i$ is one. Indeed the sums of the character $\overline\theta_i$ over the single and double three-cycle types in $P_i$ are respectively $1,-2$. All the constituent permutation actions used above are transitive under $A_6$.

For the three possible inertia types the parity matrix, with rows indexed by $5,9,10$ and columns indexed by $0,1,2$, is
$$
                        C=\begin{pmatrix}
                            1&0&1\\
                            1&0&0\\
                            0&1&1
                          \end{pmatrix}.                              \tag{9}
$$
In fact the fixed letter count $f$ is respectively $6,3,0$, and the other fixed counts are $\binom f2$ and $f(f-1)$. Use the displayed virtual formulas modulo two. The parity variation of each Artin multiplicity is the corresponding row times the active-prime vector times the dimension of the variety, by exactly the local argument in (1). The tensor version has matrix $C^{\otimes n}$, invertible over $\mathbf F_2$. The $\theta$-multiplicity of each of the $3^n$ positive tensors is one. Hence prescribing all multiplicities odd forces rank at least $3^n$. Without the absolute parity assumption, allocate disjoint sets of $\lfloor3^n/m\rfloor$ rows to each of $m$ odd-dimensional factors, and request odd multiplicities there. Invertibility gives simultaneous rank at least $\lfloor3^n/m\rfloor$ on all of them. As above the unconditional statement is for $R$, with the finiteness input converting it to the ordinary rank.

For a single factor of the auxiliary group and doubled baseline, activate types $0,1$ for three odd multiplicities, or types $0,2$ for just the $9,10$ multiplicities odd. In the latter case the total rank on $k$ is even. One way to verify this last assertion without classifying the remaining representations is to compare $us$ with $ubs$ locally on $k$. The former descends through the doubling and has even rank parity by the absolute hypothesis. At type $0$ the number of odd residue orbits is even since the degree is forty. At type $2$ there are four inertia-fixed cosets in $A_6/P_i$, one for each conjugate of the double cycle inside $P_i$, since its centralizer in $A_6$ has order nine. At these four cosets the scalar $s$ has each nonzero valuation class twice, up to one common choice of generator. These classes are Frobenius invariant since the negative reflection inverts both inertia and $\theta_i$. Thus the number of odd residue orbits at which the base multiplier cancels the scalar ramification is even. At the other cosets the ramification index three absorbs the base change. This proves even parity, with rank at least two. In using the relative good-place parity formula one can compare locally through the unramified condition. At an unchanged ramification status the two costs agree, since the cost for either nonzero scalar valuation is independent of its unit part and of the nonzero exponent by C23 §7.

### No proper scalar descent over $K$

In $A_6$ a subgroup containing $P_i$ to which $\theta_i$ extends must be $P_i$. An element outside the normalizer would give a second partition into two triples and the two corresponding Sylow subgroups generate $A_6$. Indeed triples from different partitions overlap in one or two letters. Two 3-cycles overlapping in two letters generate the alternating group on their union, and in the one-letter case conjugating one triple by the other gives an overlap of two. Adding the remaining triples therefore generates the alternating group on all six letters. This is incompatible with a nontrivial character. Inside the normalizer the quotient by $P_i$ has order four and acts on its two coordinates by signed permutations of determinant one, generated by a quarter turn. No nonidentity element fixes $\theta_i$.

For a subgroup of $A_6^n$ containing $P$, apply this argument to conjugates of the pure coordinate subgroups by each element. An element outside a coordinate normalizer would again generate that whole simple factor with pure conjugates. Inside the normalizers, invariance of the character in each coordinate forces membership in $P$. Thus no larger positive subgroup admits an extension of $\theta$. If $s$ descended to a proper intermediate field between $K$ and $k$, its cube root after that change of representative would still be in $L$, giving exactly such an extension over the positive subgroup. The same holds for $ubs$ and every base multiplier. This removes the specific scalar descent of §3. It does not prove any of the integral Selmer concentration assertions on that scalar, nor that all of the extra point directions realize prescribed old classes.


## 11. Which of the $A_6$ directions can carry a class from below?

For one factor in §10 there is a stronger necessary condition on old classes, independently of the choice of parity switches. Put $V=M(B_{ub}/L)$, using ordinary points when referring to Kummers. The remaining constituents in $\operatorname{Ind}_{P}^{A_6}\theta$ after removing $V_5,V_9,V_{10}$ are two conjugate eight-dimensional irreducibles, each with multiplicity one. To verify this, subtract the three character rows in §10 from the induced character $(40,0,1,-2,0,0)$. The remainder $(16,0,-2,-2,0,1)$ has norm two. The two constituents must be exchanged by conjugation by an odd permutation. Indeed $A_6$ has seven classes, with only the two 5-cycle classes exchanged. Besides the trivial character, the three displayed rows and the two remaining constituents there is just one other irreducible. If both constituents were fixed all the characters would be fixed, which the class action rules out. Both dimensions are therefore eight. The difference of the two characters is supported on the two 5-cycle classes with opposite values. They are real since inversion stays within each class. The norm of the difference is two, so the squared value is five. Thus the characters are conjugate over $\mathbf Q_3(\zeta)$, which does not contain $\sqrt5$.

Let $m_5,m_9,m_{10}$ denote the respective positive multiplicities over $\mathbf Q_3(\zeta)$, and $m_8$ the common multiplicity of the last two after scalar extension. With finiteness,
$$
            \operatorname{rank}B_t(k)=m_5+m_9+m_{10}+2m_8.
$$
Suppose $l$ independent first classes from $K$ become genuine on $B_t/k$ and remain independent modulo torsion Kummers on $B_{ub}/L$ under the twist identification. Then
$$
                              m_5\ge l,\qquad 2m_8\ge l.              \tag{10}
$$
In particular all the forced lower bounds of §10 together need not meet the necessary marked multiplicities.

To prove this, take the $\mathcal O=\mathbf Z_3[\zeta]$-point lattice over $L$ modulo torsion. The relevant vectors are in the $\theta$-space or its inverse. Their reductions modulo $\lambda$ are invariant under $A_6$ by functoriality of the Kummer map and the fact that the first kernel is unchanged by twisting. Hence applying any augmentation-one element of $\mathcal O[A_6]$ preserves these independent reductions. The rational dimension of the image of the $\theta$-space under each such element is therefore at least $l$.

First take an operator killing its $V_5$ part. In the deleted natural representation the $\theta$-vector, up to reversing the character, is $w=(1,\zeta,\zeta^2,0,0,0)$. The vector $(1-(14)(56))w=e_1-e_4$ has translates generating the deleted lattice, so $w$ itself is obtained by applying an element of the augmentation ideal to $w$. Subtract that element from one. Next kill $V_9$ by one minus the central projector to $V_9$. Its factor $9/360=1/40$ is integral at three and its augmentation is zero before subtraction. Finally average over the order-ten dihedral normalizer of a Sylow-five subgroup in a point stabilizer $A_5$. This kills $V_{10}$ since the fixed dimension is $(10+5(-2))/10=0$. The combined operator has augmentation one and leaves only the two eight-dimensional types. This proves $2m_8\ge l$.

For the other inequality let $A_5$ fix the first letter, and put $b=(456)$. A $\theta$-vector is fixed by $b$. There is an augmentation-one operator in $\mathcal O[A_5]$ taking every $b$-fixed vector into the $A_5$-invariant space. The two three-dimensional irreducibles are killed by subtracting their central projectors, whose scalar factor $3/60$ is integral. Their sum is defined over the base field. The four-dimensional deleted representation is killed by averaging over a 5-cycle. It remains to give an operator to apply **before** these two operations. In the five-dimensional deleted representation on six Sylow-five subgroups the $b$-fixed line is spanned by the vector $v$ equal to one on one orbit of three and minus one on the other. The $A_5$ translates of this vector up to sign give all ten partitions into triples. Indeed the ten order-three subgroups have distinct such partitions. A partition stabilizer in $S_6$ has a unique Sylow three-subgroup of order nine, so two distinct order-three subgroups of $A_5$ preserving that partition would generate a group of order nine in $A_5$, impossible. Differences of the signed vectors now give twice all the root differences of letters. Thus $v$ generates the whole deleted lattice. This lattice has zero coinvariants at three, since double transitivity takes any root difference to its negative and two is invertible. It follows that $v$ belongs to the augmentation ideal times its own cyclic module. As before, subtract an element producing $v$ from the identity. This completes the construction (the dimensions $1,3,3,4,5$ exhaust $A_5$ by its class count and degree squares).

The $A_5$-fixed vectors in an $A_6$-representation come only from the trivial and $V_5$ types, by the natural permutation action. A nontrivial $\theta$ has no trivial component, and the $A_5$-fixed dimension in each $V_5$ is one. The second operator therefore proves $m_5\ge l$.

For instance the even-parity choice forcing odd $m_9,m_{10}$ and even $m_5$ would require total rank at least six to carry even one independent old class satisfying the stated survival. The odd choice forcing $m_5,m_9,m_{10}$ all odd requires rank at least seven to carry two such classes. These conditional lower bounds are further limitations on using this construction in a small concentrated span.


## 12. Forcing the eight-dimensional summand and two copies of the five-dimensional one

Here is a repair at the level of the rank thresholds in (10). The two missing multiplicities can be forced simultaneously for **two** old directions, on one primitive scalar. This argument uses odd-dimensional signed $B/F$ with a deck-invariant polarization of degree prime to three. It works simultaneously on any finite family of such $B$ and in particular on the full odd-dimensional principally polarized surface variety. It does not assert that the necessary thresholds are sufficient for realization.

### Relative parity with unramified real multiplication at three

Let $R=\mathbf Q(\sqrt5)$, $R_3=R\otimes\mathbf Q_3$ and $\mathcal R=\mathcal O_{R_3}$. This is unramified quadratic over $\mathbf Z_3$. Consider a signed variety $Z$ with self-adjoint $\mathcal O_R$ action commuting with the signed action, and a compatible polarization perfect at three. Use $r_{\mathcal R}=\frac12 R(Z/K)$, with the rank notation of §1. The isogeny parity formula for $\lambda:Z\to Z^\chi$ applies with lengths over $\mathcal R$:
$$
                     r_{\mathcal R}\equiv
       \sum_v\big(\ell_{\mathcal R}\operatorname{coker}\lambda_v
                    -\ell_{\mathcal R}\ker\lambda_v\big)\pmod2,        \tag{11}
$$
taking three-primary terms. Indeed divide the exact Greenberg–Wiles and isogeny-index identities of C23 §7 by two before reducing. All terms are $\mathcal R$-lengths, by commutation and self-adjointness, including the dual Selmer terms. The perfect alternating finite-quotient pairing is balanced for $\mathcal R$, so the relevant lengths are even **over $\mathcal R$**. To check this, its $\mathbf Q_3/\mathbf Z_3$ values lift uniquely to $R_3/\mathcal R$ by using the trace pairing against every scalar of $\mathcal R$. Self-adjointness gives bilinearity and alternation, and the trace dual is $\mathcal R$ by unramifiedness. This proves the required evenness by symplectic elementary division. Thus (11) uses the duality identities directly, without attempting to divide an already reduced parity congruence.

Here is the useful local calculation at a good underlying place of residue cardinality $q\equiv-1\bmod3$ away from three. Suppose the inertia image on the lattice $T=T_3 Z$ is trivial or generated by $\tau$ of order three. Put $V=T\otimes\mathbf Q_3$, $V_0=V^{\tau}$ and $V_1$ the complement cut out by the kernel of the norm (zero in the unramified case). Write $T_i=V_i\cap T$. Then the local term in (11) is
$$
                       \dim_{R_3(\zeta)}V_1\bmod2 .                   \tag{12}
$$
Here $R_3(\zeta)$ acts through the original deck.

In fact the term is the length difference of the local three-primary torsions on the two signs. For $F_q$ an arithmetic Frobenius, these torsions are the fixed subgroups for $F_q,-F_q$ on $(V/T)^I$. There is an exact sequence
$$
          0\longrightarrow V_0/T_0\longrightarrow(V/T)^I
                \longrightarrow C=T_1/(\tau-\tau^{-1})T
                \longrightarrow0
$$
for nontrivial inertia, by applying $\delta=\tau-\tau^{-1}$ to a lift. The induced Frobenius action on $C$ in this presentation is $-F_q$. For trivial inertia use $C=0$. On $V_0/T_0$ the two operators $F_q\mp1$ are surjective, with kernel lengths equal by the deck operator $\lambda$ conjugating $F_q$ to $-F_q$ rationally. Their rational invertibility follows also from finiteness of local torsion on both signs. Thus it remains to count the two sign kernels on $C$.

Let $E_T$ be the perfect alternating $\mathcal R$-valued lattice pairing, suppressing the Tate twist. The expression
$$
                         E_T(\delta^{-1}x,y)\bmod\mathcal R
$$
on $C$ is perfect and symmetric. Indeed $\delta$ is skew-adjoint, and the dual lattice $T_1^\#$ is the orthogonal projection of $T$ to $V_1$ by self-duality and primitivity. Thus the radical on $T_1$ is exactly $\delta T$. The quotient is killed by three since $\delta^2=-3$ on $V_1$. Frobenius acts isometrically because it inverts $\tau$ and scales the alternating form by $q$, giving the factor $-q\equiv1\bmod3$. The rank of $F_q-F_q^{-1}$ on this symmetric space is even and its kernel is the sum of the two sign kernels, including for nonsemisimple Frobenius. Their total dimension is therefore $\ell_{\mathcal R}C\bmod2$. Finally
$$
 \ell_{\mathcal R}C
       =\ell_{\mathcal R}(T_1/\delta T_1)-\ell_{\mathcal R}(T_1^\#/T_1)
       \equiv \tfrac12\dim_{R_3}V_1\pmod2,
$$
since the second quotient is perfectly alternating, and the determinant valuation in the first term follows from $\delta^2=-3$. This proves (12). The same proof works over $\mathbf Z_3$ alone.

### The actual polarized summand

Each of the two eight-dimensional characters of §11 has an $R$-model. In the permutation representation on cosets of the order-ten group used there it occurs once, since its fixed dimension is $(8+2(1))/10=1$ by the two 5-cycle values summing to one and zero trace on involutions. The character projector over $R$ therefore gives that model. Choose a stable $\mathcal O_R$-lattice $\Lambda$ and an invariant symmetric integral form $b$ positive at both embeddings by summing a positive form over $A_6$ and clearing denominators. Use Galois descent of a product to tensor $B$ with the underlying integral Artin lattice. The descended variety has real multiplication and the polarization from the trace of $b$ and the polarization of $B$. The integral lattice need not initially be self-dual at three.

Fix this last issue by a global isogeny supported at three. Write $\Lambda_3$ for the $\mathcal R$-lattice and use its dual for $b$. In the rational Tate space take
$$
 T'=\sum_{j\ge0}\lambda^{-j}
       \big(T_3B\otimes_{\mathbf Z_3}(\Lambda_3\cap3^j\Lambda_3^\#)\big).
$$
This is Galois stable since $\lambda$ changes only by sign. Diagonalize the symmetric form over $\mathcal R$ at the odd prime three, with diagonal valuations $d_i\ge0$. In a diagonal coordinate the minimum of $2\max(0,j-d_i)-j$ is $-d_i$. Thus the new coordinate is $\lambda^{-d_i}$ times the old one. As the deck is unitary, $\lambda$ scales the alternating form by three in the two slots together. The resulting lattice is self-dual, including for the trace form, and contains the original lattice. The finite quotient specifies the isogeny, with the transported rational polarization integral on every Tate module, hence an actual polarization as in C23 §7. Real multiplication and the signed deck action preserve it in the required senses. This lattice construction works before all scalar twists.

### Independent cyclotomic sign

Use one sextic with group $S_6$ jointly disjoint from the original data as in §10, but put $K$ over the **ordinary** discriminant field rather than identifying the discriminant with the cyclotomic sign. Thus the Galois group over $K$ with $\mu_3$ included is $A_6\times C_2$, and we use $c=(12)(45)$ in the first coordinate together with the nontrivial sign in the second. This inverts $\theta$, and the proof of no proper scalar descent is unchanged. At all old places the sextic may be split. Use a split quadratic doubling as before. For a first version arrange the discriminant locally split at the switching primes. For types $0,1,2$ use respectively a split sextic, the ramified cubic together with the unramified quadratic and one rational letter, and two translates of the same ramified cubic. Each discriminant sign is trivial and the cyclotomic sign is still inert.

Apply (11) to the tensor summand over $K$ twisted by $ub$. Its rank over $\mathcal R$ is $m_8$. In detail, descent to the $A_6$-splitting field computes the $\rho_8$ multiplicity by invariants and self-duality. Passing from there to its cyclotomic quadratic extension extends scalars to $R_3(\zeta)$ by the semilinear action of the independent negative element. This gives the positive multiplicity used in §11. For either nonzero inertia type the eigenvalue counts of $\rho_8$ on $1,\zeta,\zeta^2$ are $2,3,3$ since its trace is $-1$ on both 3-cycle types. Tensoring with a good $d$-dimensional $B$ and making the scalar switch changes the nonfixed dimension in (12) from $6d$ to $5d$. In the unramified type it changes from zero to $8d$. We have proved the additional parity row
$$
                            m_8:\quad (0,1,1)\,d \pmod2 .
$$
The rows in (9) are unchanged. At any split cyclotomic auxiliary support the index is zero since $\lambda$ is a local self-isogeny away from three. Thus after doubling the old data and switching the unramified and single-cycle sites one forces **all four** multiplicities odd for odd $d$, giving rank at least five on the primitive scalar.

### Forcing $m_5\ge2$ as well

For a second version take one inert switching prime $q$ with two-power Frobenius on the original data. Use the locally separable sextic
$$
                       (X^3-\varpi)(X^2-\varpi)(X-a)
$$
with $a$ a unit, and the same other field prescriptions. Its inertia generator acts as $(123)(45)$. First double the base $F$ to $F'$ by a quadratic extension split at the old places and $q$, disjoint from all fixed data by one fresh ramification. Write $K=F'(\sqrt{\Delta})$ for the ordinary sextic discriminant field. It ramifies quadratically over each $q$-place of $F'$ and keeps the cyclotomic sign inert. After this ramified base change the remaining inertia is a single three-cycle.

Choose the correcting scalar $b$ over $F'$ itself with valuation one modulo three at one of those $q$-places, a local cube at all other fixed places, and auxiliary support split in the cyclotomic and original data fields by the ray argument. Include all previously ramified auxiliary primes outside $q$ among the fixed places. Over $K$ the selected valuation doubles, still nonzero modulo three. Consequently over $K$ the preceding single-cycle parity rows yield
$$
                       m_5,m_9\text{ even},\qquad m_{10},m_8\text{ odd}
$$
for every odd-dimensional entry.

Over $F'$ itself the ordinary deleted six-letter multiplicity for $S_6$ is odd. In the sextic letter field, of the three local factors of degrees $3,2,1$ exactly the last two retain scalar ramification, and both are inert for the sign since both have residue degree one. This gives even cost there versus odd cost on the base. The old baseline was even by doubling. On restriction to $A_6$ the multiplicity $m_5$ is the sum of this multiplicity and its discriminant-character partner. Indeed first take points over the sextic splitting field before adjoining $\mu_3$, then pass to the independently signed quadratic by semilinear descent. The index-two induction of the restricted deleted module is the sum of the original and discriminant-twisted modules. The two nonnegative summands are therefore both odd. This gives
$$
                        m_5\ge2,\qquad m_8\ge1,\qquad
                        \operatorname{rank} B_{ubs}(k)\ge5
$$
with the rank interpretation and finiteness qualification of §1. The bounds persist under multipliers from $F'$ supported at fresh split places with the previous local restrictions. The original first Selmer condition still holds since the new inert place has a local line and the other new supports can be chosen split in the line data. The scalar has no proper intermediate descent over $K$.

This construction attains both lower thresholds (10) for two independent old classes, even counting two different rational sources of the five-dimensional multiplicity before base change. It does not show that their integral point lattices glue to those classes. In particular a rank lower bound of five on a scalar factor is incompatible with forcing its entire residual stable image into just two or three dimensions.


### Qualification on the discriminant partner

The no-descent assertion in §12 has deliberately been stated over $K$. For $b\in F'$ the inactive transposition $(45)$ over $F'$ fixes the character, commutes with $c$, and normalizes $P$. Thus the scalar descends to a different degree-forty field over $F'$ outside $K$, by extending the character trivially over that transposition. The $\theta$-line in the natural deleted module is fixed by $(45)$ and its discriminant partner is negated. For classes pulled back from $F'$ this partner cannot be counted as a second old natural contribution after that descent. Indeed averaging over the transposition first preserves their invariant reductions and kills the partner. Thus the two odd summands need not solve even the natural type requirement over $F'$ itself.

## 13. Elimination of $A_6$ composition factors in the single-source argument

The no-go conclusion in §6, including its unsigned one-source variant, holds if the only nonabelian simple composition factors of order divisible by three are $A_5$ **or $A_6$**. In the signed multiple-source version assume independent same-sign letters as in §4. In particular allowing the group generated by an arbitrary number of the sextic auxiliaries, even in permutation extensions by a Heisenberg group containing the letters, does not by itself bypass the obstruction.

Here are the additional steps of the induction. This class of groups is closed under subgroups and quotients. For $A_6$ this follows without a classification of subgroups. A proper subgroup has order at most sixty since its coset action is faithful by simplicity, and the only nonabelian simple group of order at most sixty dividing $360$ is $A_5$. For the smaller divisors, Sylow counts give a normal subgroup or an embedding into the solvable $S_4$, apart from order thirty which is excluded by counting the elements of orders three and five. At order sixty simplicity gives six Sylow-five and ten Sylow-three subgroups. If there are fifteen Sylow-two subgroups they must be Klein groups by counting elements of order four, and two must share an involution since only fifteen nonidentity elements remain. Its centralizer then has order at least twelve, giving a faithful permutation action on at most five elements. Five Sylow-two subgroups give this action directly. Thus the simple group is $A_5$. If a nontrivial normal radical has been removed and a product of $A_5$ factors is present in the socle, use the $c$-stable product of all those factors in the previous proof. Otherwise take the $c$-stable socle
$$
                        N=\prod_a N_a,\qquad N_a\simeq A_6 .
$$
Write $P_a=P\cap N_a$ and $\theta_a=\theta|_{P_a}$. The letters vanish on $N$.

For each active coordinate $\theta_a\ne1$, the kernel $B_a$ of this character in $P_a$ has order three. Choose the six-letter action of $A_6$ in which $B_a$ acts by a single three-cycle. There are two available actions interchanged by an outer automorphism. To recall the construction, $\operatorname{PGL}_2(\mathbf F_5)$ acts faithfully on six points and has order $120$. Acting on the six cosets of that subgroup gives an automorphism of $S_6$, since the kernel is normal and the subgroup cannot contain $A_6$. An element of order three in the projective action has no fixed point, since a point stabilizer has order twenty. Thus this automorphism exchanges the two three-cycle types. Restrict to $A_6$.

Let $D_a\simeq A_5$ be the stabilizer of one of the three letters fixed by $B_a$ in the chosen action. Then $D_a\cap P_a=B_a$ is Sylow in $D_a$. The three choices are permuted transitively by $P_a$. The conjugacy class of $D_a$ is determined by which of the two order-three types it contains. In fact an $A_5$ subgroup containing a single three-cycle in the natural action is intransitive, since a transitive one would have point stabilizer of order ten. An intransitive one must fix one letter and act on the other five, by simplicity and the order bound for smaller symmetric groups. Apply the outer automorphism for the remaining type. Each point stabilizer is self-normalizing. Put $D_a=N_a$ in an inactive coordinate and $D_0=\prod D_a$.

For each active coordinate take $X_a$ the five-dimensional deleted representation in that chosen action. For the rest take $X_a=\mathbf1$. Write $X=\bigotimes X_a$ and let $\Gamma_0\supseteq N$ be the stabilizer of its isomorphism class. The two five-dimensional choices are different since their characters on three-cycles differ. Thus $\Gamma_0$ preserves precisely the support and chosen point-stabilizer types. It contains $P$ and is normalized by $c$ since both preserve the kernel types. Set
$$
             \Gamma'=N_{\Gamma_0}(D_0),\qquad P'=P\cap\Gamma'.
$$
Then $\Gamma_0=N\Gamma'$ and $\Gamma'\cap N=D_0$. Furthermore $P=(P\cap N)P'$. For the latter identity any $p\in P$ transports each $D_a$ to a choice belonging to the corresponding kernel, so independent motions by the $P_a$ correct it to the chosen tuple. The same correction replaces $c$ by $c'=p_0c$ for some $p_0\in P\cap N$, normalizing $D_0$ and $P'$ and satisfying $(c')^2\in P'$. It still inverts $\theta$ on $P$. In the unsigned one-source argument simply omit $c,c'$.

First project the target $\operatorname{Ind}_P^\Gamma\theta$ onto the cosets of $\Gamma_0/P$. Then restrict to $\Gamma'$ and project to the orbit of the identity coset, giving $\operatorname{Ind}_{P'}^{\Gamma'}\theta|_{P'}$. Now $D_0$ is normal in $\Gamma'$ and $[D_0:D_0\cap P']$ is a product of twenties. The restriction of $\theta$ to $D_0\cap P'$ is trivial. Therefore normalized averaging on these fibres is integral and gives precisely
$$
 \operatorname{Ind}_{\overline P}^{\overline\Gamma}\overline\theta,\qquad
       \overline\Gamma=\Gamma'/D_0\simeq\Gamma_0/N,\quad
       \overline P=P'D_0/D_0 .
$$
Here $\overline P$ is Sylow and $\overline\theta$ is induced by $\theta|_{P'}$. Each step preserves the constant vector on reduction. Restricting the letters to $\Gamma'$ and factoring through $D_0$ preserves independence because the image of $P'$ is the whole image of $P$ modulo $N$.

It remains to justify the single-source property on this smaller target. After the first projection, restriction to $N$ gives a sum of conjugates by $\Gamma_0$ of $\operatorname{Ind}_{P\cap N}^{N}\theta|_{P\cap N}$ by the coset formula. On active factors none of these has a trivial constituent. But $\operatorname{Ind}_{D_a}^{N_a}\mathbf1=\mathbf1+X_a$, so among all the occurring types only $X$ can have $D_0$-invariants, and $\dim X^{D_0}=1$. As in §6 the $X$-isotypic part of each contributing original irreducible is absolutely irreducible for $\Gamma_0$, and these parts remain distinct. Taking $D_0$-invariants gives an absolutely irreducible $\Gamma'/D_0$-module for each such part. In fact in $X\otimes Z$ these invariants are $X^{D_0}\otimes Z$. A proper nonzero $\Gamma'$-subspace would generate a proper nonzero $\Gamma_0$-subspace by $N$, since the fixed line generates $X$ and $\Gamma_0=N\Gamma'$. An isomorphism between two resulting invariant spaces extends uniquely $N$-linearly from that line and hence is $\Gamma_0$-equivariant, preserving distinctness. The source invariant spaces retain the signed structure by $c'$ and nondegenerate forms by rational orthogonal projection.

A map to the final target factors rationally through precisely these source invariant spaces by averaging over $D_0$. This source averaging need not be integral. Only the total outputs need to be integral, and they have already been obtained by integral target maps. Choose one representative in $\Gamma'$ for each element of the quotient in the equations of §4. The resulting output equations satisfy the induction hypotheses for the strictly smaller group. This proves the assertion.

This argument applies to the signed single-direction hypothesis of §§4,6. It does not rule out a successful construction with genuinely repeated rational sources, nor does it interfere with the actual rank lower bounds of §§10–12.


## 14. A sharper necessary rank in the eight-dimensional summand

In fact (10) can be sharpened to
$$
                            m_5\ge l,\qquad m_8\ge l .                \tag{13}
$$
Thus the $m_8\ge1$ parity in §12 supplies both bounds for a single class only. Two independent old classes would need a second copy of the eight-dimensional constituent, even apart from the discriminant descent.

Here is a general observation. Work over a splitting field at three containing $\zeta$ with ring of integers $\mathcal D$, and put $U=\operatorname{Ind}_{P}^{\Gamma}\theta$ with standard coset generator $e_P$. Suppose that a single absolutely irreducible subspace $V$ in its rationalization contains a vector $v\in U$ pairing nontrivially with the constant on reduction. Then there is $z\in\mathcal D[\Gamma]$ of augmentation one with $z e_P$ in $V$. Indeed expand $v$ in the translates of $e_P$ for a coset transversal and divide the resulting group algebra element by the sum of its coefficients, a unit. For any rational representation $X$ and any $\theta$-eigenvector $x$, the map $e_P\mapsto x$ extends equivariantly from induction. Thus $zx$ lies in the evaluation of $\operatorname{Hom}_\Gamma(V,X)$ on the fixed vector $z e_P$, a subspace of dimension at most the multiplicity of $V$. Independent reductions invariant under $\Gamma$ remain independent under $z$. This proves the multiplicity bound for $V$, without a multiplicity-one assumption on its occurrence in $U$.

Apply this with $\Gamma=A_6$ and $\mathcal D=\mathcal O[\sqrt5]$. Use the Hermitian form extending the standard one with conjugation fixing $\sqrt5$, so its reduction at $\lambda$ is symmetric bilinear over $\mathbf F_9$. Take the order-ten group $D_{10}$ inside the point stabilizer of letter one from §11. The lattice $U^{D_{10}}$ is self-dual of rank four, by averaging or by freeness of the action of $D_{10}$ on the forty cosets. The fixed dimensions in $V_5,V_9,V_{10},V_8,V_{8'}$ are respectively $1,1,0,1,1$ by the character rows. The self-adjoint central projector to $V_9$ is integral and has zero augmentation, so its removal leaves a self-dual rank-three lattice $L$ whose reduction contains the constant $e$. Indeed applying one minus that projector to a fixed lift of the constant gives a lift in $L$.

The $V_5$ coefficient vector defined on cosets by $f(g)=w_{g^{-1}1}$, with $w$ as in §11 and the choice of $\theta$ or inverse made to match the induced-function convention, is $D_{10}$-fixed. It is integral and lies in $L$. Its reduction is one on twenty cosets and zero on the others. Thus the Gram matrix on $e,\bar f$ has diagonal $40,20$ and off-diagonal $20$, a unit determinant at three. The fixed lines of $V_8$ and $V_{8'}$ admit primitive integral vectors in $L$. These vectors are mutually orthogonal and orthogonal to $f$ by distinctness and self-duality of the characters. They cannot both reduce orthogonal to $e$. Otherwise their nonzero reductions lie in the same one-dimensional nondegenerate orthogonal complement of $e,\bar f$, contradicting mutual orthogonality. Since conjugation over $\mathbf Q_3(\zeta)$ exchanges the two lines, preserves the forms and fixes $e$, both lines pair nontrivially with $e$ on reduction. This proves (13) by the general observation.

The argument tensors. For the $n$-fold sextic construction, each of the $3^n$ distinct positive tensor types with coordinates among $5,8,8'$ must occur with multiplicity at least $l$ if $l$ independent old classes survive as in §11. Tensor the individual integral witnesses and use the product of their nonzero augmentations. This also shows why the rank gain from the other forced constituents does not by itself address the number of prescribed directions.


## 15. Removing the individual polarization restriction in the parity construction

The real-multiplication argument gives a further repair to the absolute reference parity issue of C23 §7 (earlier note `result.md`). It works for any finite list of signed abelian varieties after a single preliminary extension of degree prime to three retaining the cyclotomic sign. It does not require the original polarization defects to be sign-isomorphic. Consequently the all-odd simultaneous lower bounds in §§1,10,12 are available after this preliminary extension even when the given factors have no individual polarizations perfect at three.

For each $B$ first reduce its invariant polarization defect $D_B=\ker(p_B)[3^\infty]$ isogenously until it is killed by $\lambda$, as in C23 §7. This reduction preserves ranks on every scalar twist and makes the deck trivial on $D_B$. In the joint finite image on the defects and sign choose a Sylow three-subgroup $P$. Its normalizer contains a negative element since the sign kernel contains $P$ and is transitive by conjugation on its Sylow subgroups. Take the odd part of the order as a power, obtaining a negative normalizer $c$ of two-power order. Pass to the fixed field of $P\rtimes\langle c\rangle$. The degree is prime to three, and the sign remains nontrivial. This step is done before choosing any of the auxiliary splitting fields.

Again take $R=\mathbf Q(\sqrt5)$ with integer ring $\mathcal O_R$ and residue field $\mathbf F_9$ at three. Replace $B$ temporarily by $Z=B\otimes_{\mathbf Z}\mathcal O_R$, that is, two copies with the regular self-adjoint real multiplication and the polarization given by the trace form on $\mathcal O_R$ tensored with $p_B$. This form has discriminant five and is positive at the real embeddings. At three the polarization defect is $D_B\otimes_{\mathbf F_3}\mathbf F_9$ with pairing the trace of the extended symplectic form. Its multiplier under Galois is the cyclotomic sign.

This symplectic $\mathbf F_9$-space has a $P\rtimes\langle c\rangle$-stable Lagrangian. In a nonzero such space the $P$-fixed subspace is nonzero and $c$-stable. Choose any irreducible $c$-submodule there. Its eigenvalues over the algebraic closure form a ninth-power orbit of some $\alpha$ of order $2^a$. A nonzero pairing between two of them would require
$$
                        \alpha^{1+9^j}=-1.
$$
Since $v_2(1+9^j)=1$, this requires $a=2$. But then $\alpha$ lies in $\mathbf F_9$ and the irreducible submodule is a line, necessarily isotropic. Thus in all cases the chosen submodule is isotropic. Pass to its perpendicular modulo itself, which has the same structure, and lift the resulting Lagrangian by induction.

Quotient $Z$ by that Lagrangian. This is an actual isogeny over the working field compatible with the two actions. The descended polarization is perfect at three by the standard isotropic quotient construction, and the real multiplication is still self-adjoint. The quotient works simultaneously for every scalar twist because the deck is trivial on the defect. As underlying varieties these models are isogenous to $B^2$ with the given twists. Consequently the rank over $\mathcal R$ in (11) is exactly the original $R(B/k)$, over every further field and twist. This is the step which permits taking the halved parity. Taking two copies and merely applying ordinary parity would give no information.

In particular the old contributions vanish after the split quadratic doubling used above. At good inert switches, (12) with trivial initial inertia gives the cost $\dim B\bmod2$. This proves the all-odd reference assertion for §§1,10. For the eight-dimensional constituent of §12, use the same isotropic quotient on $B\otimes\mathcal O_R$ and tensor it **over $\mathcal O_R$** with the rank-eight Artin lattice. In Tate modules this takes eight copies over $\mathcal R$, with the rescaling in §12 applied to the symmetric Artin Gram matrix. Equivalently the resulting model is isogenous to $B$ tensored over $\mathbf Z$ with the original underlying rank-sixteen Artin lattice. Thus the multiplicity interpretation and the costs $6d,5d$ are unchanged. One may realize the tensor using a free $\mathcal O_R$-lattice since $\mathbf Q(\sqrt5)$ has class number one, also immediate from the Minkowski bound $\sqrt5/2<2$.

This repair uses an auxiliary isogenous model of a doubled variety to compute parity. It does not give an extra independent packet coefficient in the original signed system. The induced real multiplication is already on the multiplicity space of the two copies, and their Galois action is still the original one on each.


## 16. Even the trace test needs both natural and sixteen-dimensional points

Apply the representation calculation to the full symmetric specialization of [xu_tower_orbit §§10–12](xu_tower_orbit.md), before the orientation curve. For clarity let $F$ here be the field after adjoining $\mu_3$, $L/F$ the full $S_6$ extension, $u=(123)$, $v=(456)$, $P=\langle u,v\rangle$, $K=L^P$ and $N=L^{\langle v\rangle}$. Let $B/F$ have Eisenstein action defined over $F$ and put $A=\ker\operatorname{Tr}_{N/K}B_N$. Write $m_{5,\mathrm{nat}}$ for the multiplicity of the ordinary deleted natural representation over $\mathbf Q_3(\zeta)$ on the free points of $B(L)$, as distinct from its discriminant twist. Write $m_{16}$ for the multiplicity of the irreducible restricting to $8+8'$ on $A_6$. Indeed induction of either eight-dimensional character to $S_6$ is irreducible by the exchange of the two, so $m_{16}=m_8$ in the previous notation.

Let $\eta_1,\ldots,\eta_l\in H^1(F,B[\lambda])$ remain independent modulo first torsion Kummers over $L$. Suppose only that their diagonal images $j_*\eta_i$ are genuine first shift Kummers on $A/K$, with no assumption about either companion. Then
$$
                m_{5,\mathrm{nat}}\ge l,\qquad m_{16}\ge l.          \tag{14}
$$
Thus each companion has Eisenstein rank at least $3l$ over $K$. These bounds are necessary if the old classes are genuine on either companion, by its inclusion in $A$.

Indeed the trivial Weil–Châtelet image of the diagonal cocycle supplies a triple $Q=(Q_0,Q_1,Q_2)$ of geometric $B$-points with sum zero whose differences over $K$ for the permutation action are that cocycle. The tuple $\lambda Q$ is rational on $A$, so $x=\lambda Q_0$ is a point over $N$ with $(1+u+u^2)x=0$ and first $\lambda$-Kummer equal to the old class over $L$. This use of the cochain avoids identifying the two different uniformizers. Work in the free point lattice over $L$ completed at three. The reductions of the $x_i$ are independent and invariant under $S_6$. Average each over $(23)$ and $(45)$, which preserve the two relations on $x$. The reductions are unchanged.

The first bound follows by averaging over the stabilizer $S_5$ of label one. On $v$-fixed vectors this is an integral augmentation-one operation, namely the average on forty coset representatives modulo $\langle v\rangle$. Only the trivial and natural representations have such fixed vectors, and the former has already been excluded by the norm condition. Each natural copy contributes one dimension. The analogous averaging over twenty cosets in $A_5$ also shortens the proof in §11.

For the second bound the part in the natural $A_6$-type is supported on the first triple with coordinate sum zero. Kill it by
$$
                      1-\sum_{i=1}^3 (1-(i4)(56)).
$$
This operator has augmentation one. Follow it by one minus the integral $A_6$ projector to the nine-dimensional type and then the dihedral average of §11 killing the ten-dimensional type. Of the constituents allowed by the norm and $v$ conditions only the sixteen-dimensional representation can now contribute. In each copy the initial vector after the two involution averages was constrained to a single line. Indeed the $u$-eigenvalue $\zeta$ and $\zeta^{-1}$ spaces with $v$ fixed each have dimension two, one line from each of $8,8'$. On either space $(45)$ interchanges these lines, and $(23)$ exchanges the two spaces commuting with $(45)$. The final image therefore has dimension at most $m_{16}$, proving (14).

In the six-line application $B=J_a$ and the single nonzero old mark satisfies the survival hypothesis. The disjointness in [xu_tower_orbit §10.4](xu_tower_orbit.md) supplies the same three-power torsion over $F$ and $L$, since the torsion of $J_a$ is defined over the fixed torsion field with the cube root of $a$ adjoined. Restriction is injective on $H^1(F,B[\lambda])$ because the residual module has the same invariants and $S_6$ has no homomorphism to an elementary three-group. At $R_*$ the reference scalar has nontrivial inertia on the good underlying variety and hence its global three-primary torsion lies in $B[\lambda]$. A nonzero such point has ramified first Kummer there by the inertia computation of §7, unlike the mark. This proves survival even modulo torsion, assuming throughout that the mark was nonzero over the ground field. The preliminary extensions to $F$ have degree prime to three.


## 17. Forcing the sixteen-dimensional rank inside the geometric specialization

The necessary $m_{16}\ge1$ in (14) can actually be forced in the full six-line construction of [xu_tower_orbit §§4–12](xu_tower_orbit.md), retaining its Selmer and translation conditions. No independent multiplier of the geometric scalar $a=F(v)$ is used. Here $F$ again denotes the cubic form of the surface. The procedure gives the following parities for $J_a$, and simultaneously for the twist $B_a$ of any fixed finite list of odd-dimensional signed principally polarized varieties over $\mathbf Q$ with compatible deck action. Use ordinary ranks assuming the three-primary finiteness in VII (earlier note `7.tex#L155`), or the algebraic ranks of §1 without that assumption. The subscript “nat” on $9,10$ means the extensions to $S_6$ by the ordinary pair representation minus the six-letter representation and by the exterior square of the deleted natural representation, respectively.
$$
\begin{array}{c|rrrr|rrr}
 &m_5&m_9&m_{10}&m_{16}&m_{5,\mathrm{nat}}&m_{9,\mathrm{nat}}&m_{10,\mathrm{nat}}\\
 \hline
 \text{first auxiliary prime only}&0&0&1&1&1&0&0\\
 \text{both auxiliary primes}&0&0&1&1&0&0&1
\end{array}                                                        \tag{15}
$$
The first three columns are for restriction to $A_6$, hence include the discriminant partners. For $J_a$ the natural multiplicity is positive, since the Abel points of the six labeled lines give a nonzero map from the deleted natural representation by taking differences. A difference is non-torsion by the independent translations on three labels of [xu_tower_orbit §§10–11](xu_tower_orbit.md). Thus the second row forces $m_{5,\mathrm{nat}}\ge2$. Both rows force rank at least five on each companion over $K$. Even on descending the scalar through the inactive transposition $(45)$ in §12 the second row gives Eisenstein rank at least four, comprising at least two natural directions, one exterior-square direction and one sixteen-dimensional contribution. Indeed on the active eigenline fixed by $(456)$ the transposition $(45)$ acts trivially for the ordinary $5,9,10$ by their definitions. For $16$ it retains exactly one line of the two. The field degree in this last assertion is forty over the base containing $\mu_3$.

### A collision of order six on any surface

Every smooth real cubic surface has a real line whose tangent-plane pencil has two real ramification points. Indeed the signed count of hyperbolic minus elliptic lines is three, and the tangent-plane involution on a hyperbolic line has two real fixed points. See [Kass–Wickelgren, Introduction](https://compositio.nl/Content/prize2025_KassWickelgren.pdf#page=2). The correspondence is immediate because the residual conic in a plane of the pencil meets the line precisely at points where that plane is tangent. The line and ramification points can therefore be taken over the real algebraic numbers. This shortcut to obtaining a split line was suggested by the author of the tower note.

Take a sufficiently large rational prime $q$ whose Frobenius in the finite joint Galois data is complex conjugation, specifying a place to pick the indicated conjugation. Include the lines and the two ramification points, the real algebraic frames below and $\mu_3$ in this prescription. In particular $q\equiv-1\bmod3$, and the line and ramification points are defined locally. We choose the preliminary quadratic field $H_0$ only after selecting this rational prime and the optional second one, and impose splitting at both. Use one place over $q$. The mark is locally trivial there since a line is fixed.

In coordinates $s,t,x,y$ let the line be $x=y=0$, with a general point $p=[1:0:0:0]$ away from all other lines, off the two ramification points, and the other point in its tangent-plane fibre $[0:1:0:0]$. These choices can first be made over the real algebraic numbers. Linear changes of normal coordinates give
$$
                 F=(s^2+\nu t^2)x+st\, y+O((x,y)^2),\qquad
                 \nu\ne0.
$$
Indeed the two normal derivatives have no common zero, one member of their pencil vanishes on the chosen pair, and subtracting its multiple kills the mixed coefficient of the other. The ramification points of their ratio satisfy $s^2=\nu t^2$, so $\nu$ is a square in the local field. Exclude the finite set making any required denominator bad, including those where $\nu$ is not a unit.

Prescribe $a$ with arbitrarily large valuation $m$ prime to three. For integral $z$ solve for the graph
$$
    x=x_0s+x_1t,\qquad y=y_0s+y_1t,\qquad F|_{\rm graph}=a(s+zt)^3.
$$
The differential from graph coordinates to restricted cubics is an isomorphism over the local integers by the displayed linear part. Formal inversion therefore converges on these inputs. The normalized coordinate $y_0/a$ has the form
$$
                  f_a(z)=3z-z^3/\nu+a\,g_a(z)
$$
with $g_a$ a convergent restricted series integral on the closed unit disk. In fact the linear terms are $x_0=a$, $x_1=az^3/\nu$, $x_1+y_0=3az$, $\nu x_0+y_1=3az^2$. Take $b=2\sqrt\nu+q$ locally, and let $v=(1,0,x_0,ab)$ with $x_0$ the unique small solution of $F(v)=a$. Every solution of $f_a(z)=b$ gives a line through $(v,1)$ of $Y_a$ using $w=s+zt$, since its $x_0$ agrees by uniqueness.

There is one simple local root near $-2\sqrt\nu$ and two interchanged by ramified quadratic inertia near $\sqrt\nu$. To see the latter put $z=\sqrt\nu+\sqrt q\, Z$ and divide by $q$. The residual polynomial is $-3Z^2/\sqrt\nu-1$ with two simple nonzero roots over the residue algebraic closure, and the correction from $a$ vanishes. Hensel lifting over the maximal unramified extension with $\sqrt q$ adjoined proves the assertion, since the displacements have valuation $1/2$. The three lines reduce at the limit to the contained line after transporting to the fixed threefold by $w\mapsto a^{1/3}w$.

The second tangent direction at $p$ is distinct and has nonzero cubic contact coefficient $c$, since $p$ lies on only one line. The direction is rational locally because the first is. Take $q$ large enough that $c$ is a unit. Its three lines on $Y_1$ through $(p,0)$ are simple by the tangent-direction calculation of [xu_tower_orbit §1](xu_tower_orbit.md), irrespective of the collision at the other direction. To make the comparison for varying $a$ precise, fix its local cube class of valuation one modulo three and let $a$ tend to zero through this class. Identify all $Y_a$ with the fixed local twist in this class. The point tends to $(p,0)$, and the other three lines tend to the three distinct simple lines of that twist. Their local algebra is therefore the cubic algebra of the contact coefficient divided by the fixed scalar, by the étale implicit function theorem. It is totally ramified cubic. These are disjoint from the three graph lines. We obtain a tame inertia generator of type
$$
                             (123)(45).                                \tag{16}
$$
All these conditions persist in a sufficiently small open neighborhood of the resulting $v$. The six solutions are simple. For the graph solutions the scalar root equation has nonzero derivative, and the other equations were eliminated by invertible local changes of coordinates.

### Compatibility with the ray and Hilbert conditions

At an optional second prime $q'$ with the same Frobenius prescription, take $v$ close to a point of $X$ off the lines with two distinct asymptotic directions, with $F(v)$ of large valuation one modulo three. Such a general real algebraic point can be chosen by smoothness near a real line. Include it in the prescribed constants and exclude the bad reductions of its two directions and contact coefficients. The two directions are defined over an unramified algebra, and both contact coefficients are units there. Thus the inertia type is $(123)(456)$ by the étale comparison. Again the mark vanishes locally.

Take $H_0$ imaginary quadratic as allowed in [xu_tower_orbit §12.2](xu_tower_orbit.md), prescribing the old finite square classes and splitting at the chosen auxiliary primes by weak approximation. Thus $H_0$ does not contain $\mu_3$. In the notation of [xu_tower_orbit §§5–6](xu_tower_orbit.md), put each selected place among the controls, take $v_0$ in the indicated neighborhood, and $v_0+v_1$ in an open with unit value and unramified sheets. This is compatible with the open slice and Hilbert choices there by approximation. For the monic quartic choose one simple local root near zero and three distinct roots near one at these places. The resulting quartic field $H_1$ has precisely one place of the designated type above each selected place, and three safe ones. Any other place of $H_0$ over the same rational primes can be made safe. At the previously fixed places retain the four identical local prescriptions, including the same scalar class and the same six-sheet algebra. This is possible by local constancy at an étale six-sheet fibre. There are no real places.

The new finite places contribute zero to the ray character identity (8) there, since their Frobenius fixes a line. For the degree-one exponent-one primes produced by the ray step we can also require splitting in $\mu_3$. Indeed include $\mu_3$ in the fixed Galois field and pull back the subset of allowed Frobenius elements. The character argument is unchanged since the line stabilizers still belong to that subset. Its image modulo three in the abelian ray quotient is generated already by elements in the subset trivial on $\mu_3$, since the square of every allowed element is allowed, kills the sign and represents twice its class. The final correcting class of trivial image uses the identity on the enlarged field. Thus every extra exponent-one prime is split in the cyclotomic sign. Exponent-three primes need no additional condition. The local Hilbert controls of [xu_tower_orbit §§10.1,10.4](xu_tower_orbit.md) are imposed at disjoint good places, still with the repeated or safe conditions. This retains full $S_6$ disjointness and the original local first Selmer assertions because both new primes have zero mark.

### Computation of (15)

Use the tensor and polarization argument of §12 for each indicated representation. For the first four columns take the base $H_1(\sqrt\Delta)$, with $\Delta$ the discriminant of the sextic, so the positive group is $A_6$ independently of the cyclotomic sign. For the last three use $H_1$ directly and the indicated $S_6$-representations. Formula (12) also applies after first taking invariants of an inertia subgroup of order two. Its averaging projector is integral and self-adjoint, and the complement contributes no local three-primary points to either sign.

All previously fixed places make even total contribution by the four equal copies, including their local discriminant extensions. At further split-sign places the term is zero off three. Away from the fixed places and the two new controls the ray and slice conditions leave, at a nonsplit-sign place, an unramified scalar and inertia of order dividing two. Such a place contributes zero by the preceding averaging and (12). This also covers exponent-three places. The complex terms cancel in pairs, since each base is totally imaginary of degree divisible by four and the complex kernel lengths are constant.

At the place (16) the discriminant field ramifies quadratically, retaining the inert cyclotomic sign. The inertia there is now a single three-cycle. The scalar is still ramified, with valuation doubled. The $A_6$ types $5,9,10,8$ have eigenvalue multiplicities for $1,\zeta,\zeta^{-1}$ equal to
$$
                  (3,1,1),\quad(3,3,3),\quad(4,3,3),\quad(2,3,3).
$$
The nonfixed dimensions after the scalar twist are $4,6,7,5$ times the dimension of the original variety, giving the first four columns. At the optional second place the discriminant is unramified. If it splits, the two terms have the same parity by (12). If inert, the residue field now contains the cube roots of unity. In either case the total is even.

Over $H_1$ itself at (16), first take invariants of $(45)$. On the three ordinary $S_6$ types the $u=(123)$ multiplicities there are
$$
                        (2,1,1),\quad(2,2,2),\quad(2,2,2).
$$
For the nine-dimensional type this follows by counting fixed unordered pairs and subtracting fixed letters at $1,(45),u,u(45)$. For the exterior square, the negative part of the natural space under $(45)$ is one-dimensional, so only the exterior square of its positive part remains. This gives costs $3,4,4$. At the optional second place the double three-cycle gives multiplicities $(1,2,2),(3,3,3),(4,3,3)$, hence costs $3,6,7$. All costs are multiplied by the same odd dimension. This proves (15).

Thus one can force the first missing rank in the actual geometric family and even a second copy of its natural representation. These calculations do not force two copies of the sixteen-dimensional representation on a simple factor. Nor do they prove that the required integral lattices of any two constituents glue to the given old class. In particular (14) is a necessary condition and the parities in (15) do not prove sufficiency.


## 18. An exact congruence on three separate Artin point lattices

The full symmetric family admits a more explicit test than computing the glued companion lattice first. Use §16 notation with $B=J_a$ for the reference fivefold. Let $t=(45)$, $\mathcal O=\mathbf Z_3[\zeta]$, and let
$$
                  V=J_a(L)_{\rm free}\otimes\mathbf Z_3.
$$
Write $U_i$ for the geometric Abel point of the line of label $i$ relative to the chosen branch origin. Its Galois differences after fixing the label are the common residual cocycle up to sign. Put $C=3U_1\in V$. The purity of this definition concerns the point before dividing by three. Specifically, the differences are killed by three and changing the branch origin adds only torsion. For $s=5,9,10,16$ let $V[s]$ denote the indicated **ordinary** $S_6$-isotypic subspace in the rationalization, using the extensions specified in §17, and put
$$
     Y_s=\{x\in V\cap V[s]: ux=\sigma x,\ vx=x,\ tx=x\}.
$$
These are saturated power-of-three lattices, obtained on each individual rational Artin type. Either consistent convention for the active orientation can be used. Then the following is an equivalence for genuineness of the old surface mark on the companion over $K$:
$$
        \boxed{\qquad C\in Y_5+Y_{10}+Y_{16}+3V.\qquad}              \tag{17}
$$
By the symmetry exchanging the active orientations, if one works then both work. In particular there are no unknown cross-constituent denominators beyond the single reduction in (17). Even though $C$ is a division datum of the line, the test only uses the point lattice of $J_a$ over the six-sheet splitting field. No auxiliary extension for the test is required.

### The lift lattice and its torsion

It is useful to give a direct form of the lift argument of [xu_tower_orbit §§8–12](xu_tower_orbit.md). In $V\otimes\mathbf Q_3$ put $b_i=C_i/3$ for $C_i=3U_i$ and
$$
                  W=V+\mathcal O b_1.
$$
One has $b_i-b_j\in V$, $\lambda b_i\in V$ and $\sum_i b_i=0$ by the line differences and the sum argument of [xu_tower_orbit §15](xu_tower_orbit.md). The $S_6$ action permutes the $b_i$. The Kummer of $\lambda U_i$ over $L$ is the old mark up to sign and is independent of torsion by §16. Thus $\lambda b_i$ is primitive in $V$ and $b_i\notin V$. The quotient $W/V$ has dimension one over $\mathbf F_3$ with trivial group action. Write $\chi$ for the quotient map taking $b_1$ to one. A genuine realization implies an element of $W$ satisfying
$$
                  \chi(y)=1,\quad uy=\sigma y,\quad vy=ty=y.          \tag{18}
$$
Indeed choose a cochain killing the marked Weil–Châtelet class on the twisted fivefold. Over the field fixing all labels it differs from $U_1$ by an actual point, after a choice of the sign. Rational free classes, defined by taking three times the cochain and then dividing by three in characteristic zero, give the first three relations. Average over $t$ to get the last one.

For clarity here is the converse, including the extra descent from the full splitting field. First return to ordinary integral free classes by flatness applied to the common kernel equations and the quotient of order three. More explicitly the lattice generated by the integral free points and $b_1$ is stable under $\sigma,S_6$ and its completion is $W$. Its quotient by the ordinary free points has order three. Hence an element with (18) is represented before completion by $U_1+P$ with $P\in J_a(L)$. For $g$ over $K$ write $j(g)$ for the exponent of $u$ in its image in $P_3=\langle u,v\rangle$. If $\eta^*$ denotes the actual residual cocycle of the chosen branch origin, with the sign giving $g U_i=U_{g i}+\eta^*(g)$, the errors
$$
              \sigma^{-j(g)}g(U_1+P)-(U_1+P)-\eta^*(g)
$$
are torsion points in $J_a(L)$ by (18). These errors form a cocycle factoring through $P_3$ for the twisted action, since the deck fixes the residual cocycle. The same is true on adjoining $t$ to $P_3$, extending $j$ by zero there.

On three-primary torsion the latter action is trivial. Indeed the disjointness and scalar inertia at $R_*$ used in §16 give $J_a(L)[3^\infty]=J_a(F)[3^\infty]\subset J_a[\lambda]$. Thus the three-primary part of the error is a homomorphism, killing $v$ because $tvt^{-1}=v^{-1}$. Multiply $U_1+P$ by an integer congruent to one modulo three killing all prime-to-three errors. This preserves the desired residual cocycle. At a chosen place over $R_*$ the decomposition group is $P_3$ with the active extension $N/K$ unramified cubic and the reference scalar ramified over $N$. The branch origin is defined locally since the branch lines split. Here the adjusted cochain is a local point over $N$, by the vanishing of the error on $v$. The local projection to three-primary torsion is canonical since the local group has an open pro-residue-characteristic subgroup. Its image is killed by $\lambda$ by scalar inertia, and the active generator and deck act trivially on that image. Projecting the remaining error of $u$ therefore gives zero. Since this error is three-primary, it vanishes globally as well. We obtain a cochain killing the marked class on the companion, proving the converse to (18).


### The integral projections at three

Consider $D=\operatorname{Ind}_{\langle u\rangle\times S_{\{4,5,6\}}}^{S_6}\theta$ over $\mathcal O$ with $\theta(u)=\zeta$. Rationally it is the multiplicity-one sum $5+9+10+16$ by §17 and dimension $40$. Let $e_s$ be the rational orthogonal projectors on $D$. Then
$$
             e_9D\subset D,\qquad 3 e_sD\subset D\quad(s=5,10,16).
                                                                    \tag{19}
$$
The first assertion follows from the central idempotent with factor $9/720$. In the coset basis, entries of $e_s$ have the form
$$
          \frac{s}{40}\frac{\langle g w_s,w_s\rangle}
                                  {\langle w_s,w_s\rangle},
$$
up to units and conjugation, for a vector $w_s$ of the given character in the indicated representation. This follows by mapping the coset generator to $w_s$, composing with the adjoint and computing the scalar by the trace. Take $w=w_5=(1,\zeta,\zeta^2,0,0,0)$ or its conjugate as appropriate. Its norm is three, proving the assertion for $5$. Put $a_0=(1,1,1,0,0,0)$, $\mathbf1=(1,\ldots,1)$ and take
$$
         w_{10}= w\wedge(2a_0-\mathbf1)
               = -w\wedge\mathbf1+2\lambda z\wedge a_0,\qquad
         z=(w-a_0)/\lambda .
$$
Its norm is eighteen. All pairings with its translates are divisible by three. Indeed the first terms pair with a factor six, the last terms with a factor $\lambda\bar\lambda$, and mixed terms use the sums of the coordinates of $z,a_0$, respectively $-3/\lambda,3$, with one outer factor of $\lambda$ or its conjugate. This proves the assertion for $10$ and subtraction gives it for $16$.

For any $y$ as in (18) the map from the induced lattice taking a coset generator to $y$ lands in $W$ and intertwines isotypic projections. A pure vector in $W$ of one of these types satisfying the eigenconditions must lie in $V$. Otherwise multiplying by $\lambda$ gives a free point reducing to a nonzero multiple of the old mark over $L$, and the proof of (14) shows nonzero projections to **both** $5$ and $16$. In fact the same assertion holds for any eigenvector missing either of those two types. Thus (19) gives $e_9 y\in V$ and $3e_s y\in Y_s$ for the other three. Subtracting the former before multiplying by three proves the necessity of (17). Conversely divide a sum of the three indicated pure vectors in (17) by three. This yields an element of $b_1+V$ with the required eigenconditions, proving sufficiency.

### When the natural rank is minimal

Suppose $m_{5,\mathrm{nat}}=1$ and use the signed descent of [xu_tower_orbit §12.2](xu_tower_orbit.md), with the reversing involution fixing label one. The vector
$$
           p=b_1+\zeta^{-1}b_{u1}+\zeta^{-2}b_{u^2 1}
$$
generates $Y_5$. It is primitive even in $V$ by the saturated geometric line calculation (or by taking its nonzero coefficient differences on the independent translations). It is fixed by the semilinear reversing involution, as is $b_1$. In this case (17) simplifies further to
$$
                C-p\in Y_{10}+Y_{16}+3V.                             \tag{20}
$$
Indeed write the coefficient of $p$ in (17) as $c$. Averaging over the reversing involution first leaves $c\in\mathbf Z_3$. Apply the forty-coset stabilizer average of §16, which preserves $3V$ on $v$-fixed inputs and kills the other two types. Since $\sum_i b_i=0$, the projection of $p$ is $(6/5)b_1$. Thus $(2c/5-1)b_1\in V$, so $c\equiv1\bmod3$. This proves (20).

If also $m_{10,\mathrm{nat}}=0$ and $m_{16}=1$, let $q_{16}$ generate $Y_{16}$. Then (20) is exactly the condition
$$
                  q_{16}\equiv C-p\pmod{3V}
$$
up to multiplying the generator by an Eisenstein unit at three. The required residue is primitive since $C=-\lambda^2 b_1\in\lambda V$ and $p$ is primitive. In particular the sixteen-dimensional point must first reduce to the known nonzero geometric eigenline modulo $\lambda$, and the next digit is prescribed. The first row of (15) is compatible with these minimal ranks on the three indicated types. It does not imply them, or the required congruence. More generally (17) identifies exactly what additional data beyond the Artin orders are required on this family.


## 19. A second multiplicity obstruction, from the four-letter stabilizer

There is a further restriction on (17)–(20). In the unmodified geometric family suppose the reference fivefold has a single ordinary natural copy. Then success forces an ordinary exterior-square copy as well. In particular the last case of §18 with no such copy **cannot** succeed. A stronger inequality for several old directions is
$$
              m_{5,\mathrm{nat}}+m_{10,\mathrm{nat}}\ \ge\ 2l .       \tag{21}
$$
The hypotheses for (21) are the following. Take any Eisenstein target as in §16 with its free point lattice $V$ over $L$. For $l$ old classes suppose there are pure natural rational vectors $b_{j,i}$, permuted in the first subscript under the six-letter action, with zero sum over $j$, such that

* $\lambda b_{1,i}\in V$ represent their old first Kummers over $L$ and are independent modulo $\lambda V$,
* all $b_{j,i}-b_{k,i}$ belong to $V$ and the $l$ differences for $(j,k)=(1,2)$ are independent modulo $\lambda V$.

The single mark has these properties by §18 and the independent translations on the six labels. The hypotheses also hold for projections by fixed integral Eisenstein maps whenever the projected old classes survive independently and the same full translation test of [xu_tower_orbit §10](xu_tower_orbit.md) is imposed. Indeed a relation among the point differences modulo $\lambda$ would imply that the corresponding linear combination of the maps kills the source $\lambda$-torsion, by taking Galois differences of divisions over the infinite torsion field. That would contradict independence of the projected old classes. The maps here must be equivariant for the full group being used. Under these hypotheses (21) is necessary for simultaneous genuineness on one companion.

### Proof

Let $m=m_{5,\mathrm{nat}}$. Express the ordinary natural component as the tensor of a multiplicity space with the six-letter deleted representation, with
$$
              f_j=e_j-\tfrac16\mathbf1,\qquad b_{j,i}=f_j\otimes t_i.
$$
Here $e_j$ denotes a coordinate vector. Define two lattices in the multiplicity space by
$$
 T=\{t:(f_1-f_2)\otimes t\in V\},\qquad
 H=\{t:f_1\otimes t\in V\}.
$$
They have rank $m$ over $\mathcal O$, and $6T\subset H\subset T$ by conjugating and summing or differencing. The classes of the $t_i$ are independent in $T/\lambda T$ and the classes of $\lambda t_i$ are independent in $H/\lambda H$. If $d$ is the dimension of the image of $H$ in $T/\lambda T$, the latter independence gives
$$
                            m-d\ge l.                                \tag{22}
$$

Let $x_i\in V$ be genuine point representatives in the active character space, reducing to $\lambda b_{1,i}$ modulo $\lambda V$. We average over $t=(45)$ and remove the nine-dimensional projector. These operations leave the reductions unchanged, by their invariance under $S_6$ and integrality of the central projector of augmentation zero. On the free module of combinations of the $x_i$, the kernel of projection onto the ten-dimensional type has rank at least $l-m_{10,\mathrm{nat}}$ and is saturated. Indeed the character space there is one-dimensional in each ordinary copy. We therefore have at least that many combinations independent on reduction with the ten-dimensional component absent.

Take any such combination $x$ and the matching combination $t_0$ of the $t_i$. Let $A_1,A_{12}$ be the averages over the stabilizer of label one and the pointwise stabilizer of labels one and two. On $v$-fixed vectors both averages are integral, using respectively forty and eight coset representatives modulo $\langle v\rangle$. They preserve the first reduction of $x$. Both kill the sixteen-dimensional representation. Indeed the ordered pair permutation representation contains just $1,5,5,9,10$. Hence $A_1 x=f_1\otimes q$ with
$$
                  q\in H,\qquad q-\lambda t_0\in\lambda H .
$$
For the active eigenvector $w=e_1+\zeta^{-1}e_2+\zeta e_3$, the first average is $(6/5)f_1$ and the second is $(1-\zeta/4)f_1+(\zeta^{-1}-\zeta/4)f_2$. Consequently
$$
 A_{12}x=(c_1 f_1+c_2 f_2)\otimes q,\quad
 c_1+c_2=-5\zeta/4\equiv1\bmod\lambda,\quad
 c_2=(5/6)(\zeta^{-1}-\zeta/4),\quad v_\lambda(c_2)=-1 .
$$
Since $A_{12}x-A_1x\in\lambda V$, subtracting $(c_1+c_2-1)A_1x$ gives $c_2 q\in\lambda T$. Hence $q\in\lambda^2 T$ and $t_0\in H+\lambda T$. The independent combinations found above remain independent in $T/\lambda T$. Thus $d\ge l-m_{10,\mathrm{nat}}$, which together with (22) proves (21).

For the degree-forty companion after the inactive transposition descent the necessary rank is therefore at least $3l$. For the degree-eighty companion add a further $l$ from the second active line of each sixteen-dimensional copy, giving **at least $4l$**. The argument uses the oriented character, so it does not strengthen (14) for trace genuineness alone. For the single surface mark with the first row of (15), success on the degree-forty companion needs rank at least four by parity. This improves the elementary rank-two bound in that family.


## 20. Realizing all three necessary parities, and the remaining residual test

### The third auxiliary prime

There is another available local prescription in §17. Choose a new sufficiently large rational prime with the same Frobenius prescription, again split in the subsequently chosen $H_0$. Run the graph calculation at that prime, now taking $b=0$. The reduction of $3z-z^3/\nu$ has three simple roots over the residue algebraic closure, since the prime is away from two and three and $\nu$ is a unit. The three graph lines are therefore unramified. The other three are still permuted by cubic inertia. This time the inertia is a single three-cycle and the scalar has valuation one modulo three. Use exactly one special quartic branch and three safe ones as in §17.

The discriminant is unramified, so this leaves the first four columns of (15) unchanged. On the ordinary $S_6$ columns the respective nonfixed dimensions after scalar twisting are $4,6,7$ times the original dimension. Hence the third auxiliary prime toggles just $m_{10,\mathrm{nat}}$ among those three columns. In particular using the first and third auxiliary primes gives
$$
          m_{5,\mathrm{nat}},\quad m_{10,\mathrm{nat}},\quad m_{16}
                        \quad\text{all odd}.                         \tag{23}
$$
One can therefore force one copy in each of the three types in (17) while retaining the full geometric specialization. The second and third primes independently control the first two parities in (23) once the first prime has forced the last one.

### The rank bounds alone are sharp as lattice statements

Here is a model within the same monomial representation. It concerns only the equivariant lattice and the specified geometric sublattice. No assertion of arithmetic realization of the model is involved. Use the lattice $D$ of §18, take $W=(1-e_9) D$, and set $y=(1-e_9)e_H$ with $e_H$ the distinguished coset generator. The sum of coset coordinates modulo $\lambda$ defines $\chi$ on $W$ with $\chi(y)=1$. Put $V=\ker\chi$. The stabilizer average $b_1=A_1 y$ has $\chi(b_1)=1$ and is pure natural. Its six translates $b_i$ sum to zero. They span a saturated copy of the coweight lattice in $W$. Indeed the coordinates of the stabilizer average of the coset generator on reduction are constant nonzero on the twenty oriented triples containing label one and zero elsewhere. The nine-dimensional component averages to zero. The incidence matrix for the six labels and triples has kernel exactly the constant line over $\mathbf F_3$, by comparing triples differing in one label. Thus these six vectors have reduced rank five. This also makes $b_1-b_2$ primitive in $V$, and $\lambda b_1$ is primitive there because $b_1\notin V$.

All conditions of (18) now hold with one copy each of $5,10,16$. The model can be taken signed, by reversing the active orientation and conjugating the coset coefficients under the involution. Taking $l$ independent copies realizes equality in (21) and $m_{16}=l$ for the analogous $l$-dimensional quotient and independent geometric data. This limits any attempted strengthening based only on the preceding rational multiplicity and saturation assumptions.

### A one-digit criterion on the trace lattice

There is also a version using a single residual digit of a different integral lattice in the same splitting field. Put $R=(23)$, $\pi=u-u^2$, $N=1+u+u^2$ and
$$
         Y^-=\{z\in V:vz=tz=z,\ Rz=-z,\ Nz=0\}.
$$
Then (17) is equivalent to
$$
                         \lambda b_1\in\pi Y^-+\lambda V.            \tag{24}
$$
Given (18), take $z=(y-Ry)/2\in V$. Its norm is zero and $\pi z=\lambda(y+Ry)/2\equiv\lambda b_1\bmod\lambda V$. Conversely for such a $z$ the rational vector $y=z+\pi z/\lambda$ belongs to $b_1+V$, and $\pi y=\lambda y$ because $\pi^2=-3$ on the norm kernel. This is exactly the required active eigenvalue there. The other conditions in (18) hold by construction. One may also require $z$ to have negative sign under the independent cyclotomic involution fixing the six labels, by projecting the congruence to this sign. This conjugates $\lambda$ and fixes $b_1$.

Thus the old line to be tested is prescribed in the first reduction of the free point lattice over the full splitting field. The other line supplied in [xu_tower_orbit §15](xu_tower_orbit.md) is already in $\pi Y^-$ on reduction, as is seen by taking $z=b_2-b_3$. It has opposite cyclotomic sign to $\lambda b_1$ and does not suffice. The trace lattice in (24) retains the integral gluing, whereas (17) separates the three Artin lattices at cost of the second digit.


## 21. A limitation specific to exchanged scalar pairs

There is a different issue when $K=k(\zeta)$, $\zeta\notin k$, and the two factors are exchanged by the cyclotomic involution. In additive cube-class notation write the first scalar as $a+\rho$ with $a$ fixed and $\rho\ne0$ negated by that involution. In particular $K(\sqrt[3]\rho)/k$ is cyclic of degree six, since both the root of unity and the scalar are inverted. Over $K$ the character $\xi$ of its cyclic cubic subgroup is therefore **fixed**, not inverted, by conjugation from $k$. This is the case of the anti-invariant ratio in [exchange_split §12](../alternative-endpoints/exchange_split.md).

Consider $a+\rho+t$ for $t$ from any extension $H/k$ of degree prime to three avoiding $\mu_3$. There is no alternate negative symmetry reversing its Kummer character on a Sylow three-subgroup, even after changing the negative element of the auxiliary construction. Work in a finite joint Galois group over $k$ through which the relevant scalar characters factor over their fields of definition. Take a Sylow three-subgroup $P$ of the positive group inside the group fixing $H(\zeta)$. Choose a negative $c$ fixing $H$ and normalizing $P$, by conjugacy of Sylow subgroups. Scalar descent to a field of degree prime to three with prescribed positive group containing $P$, via a negative element normalizing that positive group, requires a negative normalizer $c'$ of $P$ in the same stabilizer after correcting by a positive element. Its action on the restricted Kummer character $\phi=\theta\xi$ must give $\phi^{-1}$, where $\theta$ is the character of $b$ and $\theta^c=\theta^{-1}$. This cannot occur. Indeed $n=c'c$ normalizes $P$, is positive and shifts $\theta$ by $\xi^{2}$ or its inverse. The quotient of the positive normalizer by $P$ has order prime to three on every finite quotient, and $\xi|_P$ is nontrivial and fixed by this normalizer. Iterating the shift gives a contradiction. In particular it excludes a second negative symmetry in the prescribed positive field even when the Galois closure contains the cube root of $\rho$.

### Even a single old character can require an unsigned summand

Here is a stronger representation-theoretic statement, for the auxiliary groups of §§6 and 13. Let $\Gamma$ be finite with no nonabelian simple composition factors of order divisible by three except possibly $A_5,A_6$. Let $P$ be Sylow, $c$ negative normalizing $\Gamma,P$ with $c^2\in P$, $\theta:P\to\mu_3$ inverted by $c$, and $\xi:\Gamma\to\mu_3$ a nontrivial character fixed by $c$. Set
$$
              U=\operatorname{Ind}_P^\Gamma(\theta\,\xi|_P)
$$
with its standard integral lattice. Work over a sufficiently large coefficient field at three. Write $U_{\rm s}$ for the sum of **all** rational isotypic components whose absolute simple type is isomorphic to its conjugate dual under $g\mapsto cgc^{-1}$. More precisely the operation on simple types is $V\mapsto (V^\vee)^{c}$, where the superscript twists the group action. It suffices here to include every individually fixed type without imposing any further conditions on its form. Put $U_{\rm s,int}=U_{\rm s}\cap U$. Reduction below is at the maximal ideal. Neither of the following is possible in the image of that lattice on reduction:

1. The constant vector $e$ on the cosets.
2. All vectors $e\alpha(g)+(g-1)b$, $g\in\Gamma$, for one $b\in\bar U$ and one nonzero homomorphism $\alpha:\Gamma\to\mathbf F_3$.

There is no multiplicity restriction in this assertion. The conclusion is specific to $\xi\ne1$ fixed by the negative element.

For the proof use simultaneous induction for these two statements. If $O_{3'}(\Gamma)$ is nontrivial, the averaging and quotient step of §6 applies to both, as $\xi$ and the letter are trivial on that subgroup. For $N=O_3(\Gamma)\ne1$, first suppose that $\xi|_N\ne1$. The types occurring on this normal subgroup in $U$ are the conjugates of $\delta\,\xi|_N$ with $\delta=\theta|_N$. To have a fixed simple type as above would require $\delta^g=\delta\,\xi^{-2}|_N$ for some $g\in\Gamma$. But $g$ then normalizes the stabilizer of $\delta$, since the twisting character is invariant. That stabilizer contains $P$, so $g^m$ lies in it for some $m$ prime to three, contradicting iteration of the shift. Thus $U_{\rm s}=0$ in this case, and the second possibility is excluded by applying normalized augmentation.

If $\xi|_N=1$, the stabilizer step and character removal of §6 work unchanged. When the letter is nontrivial on $N$ in the second case one first reduces to the first case, by evaluating on an element of $N$, since $N$ acts trivially on all reduced cosets. Otherwise the letter descends. All participating positive stabilizers contain the Sylow subgroup, so both a nonzero descended letter and the twisting character $\xi$ stay nonzero. The stabilizer on an isotypic part preserves the fixed-type condition by Clifford theory. The character being removed is inverted by $c$, which also preserves that condition.

In the remaining case take the product of simple socle factors used in §6 or §13. Both the letter and $\xi$ vanish on that product. Thus the exact same integral maps of the targets apply after twisting by $\xi$, and preserve constants and the displayed coboundary equations on reduction. In the $A_5$ case use the integral tensor factor and its functional of §6. In the $A_6$ case use the three projections of §13. The new character is the product of the inverted character there and the restriction of $\xi$ descended to the quotient, which is nontrivial because the quotient Sylow group has the full image of the original one. It remains fixed under the corrected negative element. In both cases the rational contribution of each original fixed simple type passes through fixed simple types of the smaller group. The argument in those sections only needs that taking the conjugate dual commutes with the isotypic construction, which follows from the preserved self-dual rational tensor factor or the preserved one-dimensional invariant line. The induction therefore applies to the images of the entire integral outputs, without taking any individual rational summand integrally. This proves both assertions.


## 22. A single irreducible constituent detects every old character, including inflated ones

There is a stronger form of the preceding results. It removes the single-source, sign and disjointness hypotheses from a multiplicity obstruction. Unlike the restriction argument of §14 it applies to old classes that become zero over the auxiliary splitting field.

**Representation statement.** Let $\Gamma$ be a finite group as in §13, $P$ a Sylow three-subgroup and $\phi:P\to\mu_3$ arbitrary. Put $D=\mathbf Q_3(\zeta)$, $\mathcal O=\mathbf Z_3[\zeta]$, and let $U=\operatorname{Ind}_P^\Gamma\phi$ have its usual coset lattice. There exist a subgroup $H\le\Gamma$, an absolutely irreducible constituent $\rho$ of $U_D$ of dimension prime to three, and a linear form $F:U\to\mathcal O$ with all three properties below.

1. Restriction of homomorphisms $\Gamma\to\mathbf F_3$ to $H$ is injective. Equivalently $H$ maps onto every three-group quotient of $\Gamma$, by the elementary Frattini property.
2. On the reduced coset module $\bar F$ is $H$-invariant and takes the constant vector to one.
3. The rational span of the $\Gamma$-translates of $F$ in $U_D^\vee$ is **one copy** of $\rho^\vee$, regardless of the multiplicity of $\rho$ in $U_D$.

If a negative $c$ as in §6 inverts $\phi$, we can take $\rho$ fixed under conjugate duality. If instead $\phi=\theta\xi|_P$ where $c$ inverts $\theta$ and fixes a nontrivial cubic character $\xi$ of $\Gamma$, we can take $\rho=\rho_0\otimes\xi$ with $\rho_0$ fixed under conjugate duality. This $\rho$ is not fixed under conjugate duality. Indeed $\rho_0\simeq\rho_0\otimes\xi^2$ would contradict determinants because $3\nmid\dim\rho_0$.

Here is a proof of the statement. We use induction and the concrete target maps of §§6 and 13, now tracking the orbit of the **dual vector**. The one-element group is immediate. Whenever we first project onto cosets of a subgroup $\Gamma_0\supset P$, the dual of this projection is extension of a form by zero on the remaining cosets. If the orbit inside $\Gamma_0$ spans one simple type lying over a type of a normal subgroup $N$ with stabilizer exactly $\Gamma_0$, its full orbit spans the corresponding irreducible induction. Indeed the translates have pairwise distinct $N$-types and each is simple under its stabilizer. The dimension multiplier is $[\Gamma:\Gamma_0]$, prime to three. Also the restriction of any nonzero $\mathbf F_3$-character of $\Gamma$ to $\Gamma_0$ remains nonzero by the Sylow test.

For $N=O_{3'}(\Gamma)\ne1$ use the integral normalized quotient onto induction on $\Gamma/N$ and pull back the functional from there. For $N=O_3(\Gamma)\ne1$ take $\Gamma_0$ to be the stabilizer of $\phi|_N$. If proper, project to its cosets and use the preceding induction argument with the inverse character on the dual side. If it is all of $\Gamma$, divide by the character from the corestriction construction of §4 and descend to $\Gamma/N$. Pulling back and restoring the character does not change the required reductions. Whenever we take a quotient in these steps, the new subgroup $H$ is the full preimage of the subgroup furnished by induction. A character vanishing on it vanishes on $N$ and hence is zero by induction.

In the remaining case take a product $N$ of simple factors of the socle as in §§6 and 13. For $A_5$ factors first pass to $\Gamma_0$ and the integral quotient $U'$ of §6. In the integral tensor presentation $U'=L\otimes\overline U$ there take $f_L\otimes F'$ where $f_L$ lifts normalized augmentation and $F'$ is obtained inductively on $\Gamma_0/N$. Here $\overline U$ denotes induction on that smaller group, before reduction of coefficients. The orbit on the dual side spans the tensor of $L_D^\vee$ with the single simple orbit of $F'$. This is irreducible since $N$ acts irreducibly on the first factor and trivially on the second. Its dimension multiplier is a power of five. The dual of the target quotient injects this copy, and induction from $\Gamma_0$ to $\Gamma$ is irreducible by the $N$-type stabilizer property in §6. The subgroup obtained by lifting from $\Gamma_0/N$ satisfies both reduction assertions by the invariant reduction of $f_L$ there and perfectness of $N$.

For $A_6$ factors use the groups $\Gamma_0,\Gamma',D_0$ and the map to induction over $\Gamma'/D_0$ from §13. It is surjective and $\Gamma'$-equivariant after the first projection. Pull back $F'$ from that quotient. The $\Gamma'$-span on the dual side is an irreducible space $Z$ fixed by $D_0$. As in §13 only the tensor $X^\vee$ can contribute to $D_0$-invariants, and $(X^\vee)^{D_0}$ has dimension one. Thus the $N$-span of $Z$ is of dimension $\dim X\dim Z$ and its $D_0$-invariants are precisely $Z$. It is stable under $\Gamma_0=N\Gamma'$ and irreducible, since a proper nonzero submodule would give a proper nonzero $\Gamma'$-submodule of $Z$ on taking $D_0$-invariants. Again the multiplier is a power of five and the full induction irreducible. Take $H$ the preimage of the inductive subgroup in $\Gamma'$. Although $[\Gamma_0:\Gamma']$ can be divisible by three, all characters of $\Gamma_0$ kill $N$, with $\Gamma'/D_0\simeq\Gamma_0/N$, so the required injectivity holds. The reduction of the functional is $H$-invariant with the stated value by the coset and fibre maps.

All the chosen types in these arguments are absolutely irreducible over $D$. For the signed assertion use exactly the extensions and corrected negative elements in §§6 and 13. At the stabilizer steps the chosen normal type is preserved under conjugate duality and so is its induction. In the tensor step the first factor is rational orthogonal and extends to the automorphism action there. At the line-invariant step the corrected negative element preserves $D_0$ and its invariant line, and the $N$-span is determined by the simple quotient type on that line. Conjugate duality therefore fixes it if it fixes the quotient type. Correcting the negative element by an inner automorphism does not change the full induced type. Twisting the whole claim by $\xi$ gives the last assertion, since its reduction is trivial.


### Consequence for arbitrary rational sources

Let $V$ be any rational $\Gamma$-module over $D$, $A_i:V\to U_D$ equivariant, and suppose the total vectors $A_i(x_g)$ are integral with reductions
$$
                      e\alpha_i(g)+(g-1)b_i ,
$$
for linearly independent homomorphisms $\alpha_1,\ldots,\alpha_l:\Gamma\to\mathbf F_3$. No relation among the input vectors $x_g$ is required. Then
$$
                     \operatorname{mult}_{\rho}(V)\ge l .            \tag{25}
$$
Indeed choose $g_j\in H$ giving an invertible evaluation matrix. Then $F A_i(x_{g_j})$ is invertible on reduction. Yet each $FA_i$ belongs to the evaluation at $F$ of the maps from the single orbit representation $\rho^\vee$ to $V^\vee$, a space of dimension at most $\operatorname{mult}_\rho(V)$. This proves (25). The argument works also for a simultaneous mix of old constants and linearly independent homomorphisms whenever the matrix after restriction has full rank. In particular the unsigned and multiple-source versions require no pairwise inequivalence assumption. A single prescribed constituent, depending only on the auxiliary representation, needs all $l$ copies.

### Consequence for actual points with a uniform ramified scalar

There is an arithmetic version without a common rational source for the individual cocycles. Let $K$ contain $\mu_3$ and $\Omega/K$ have group $\Gamma$ as above. Let $B/K$ have an Eisenstein action and $M=B[\lambda]$. Use the same $U,P$ and set $K'=\Omega^P$, so $[K':K]$ is prime to three. Over $K'$ take the scalar twist of $B$ with descent character $\phi$ in the convention that restriction of scalars corresponds to $U$. The following two hypotheses suffice.

* The image on $M$ over $K$ is a three-group. This includes the constant elliptic kernel, or restriction of fixed positive data to a Sylow three-subgroup.
* At a place $w\nmid3$ unramified in $\Omega$, inertia acts on $B[3^\infty]$ by a nontrivial scalar deck group, and the old classes are unramified there. This holds for a common reference scalar ramified at a fresh good place of the untwisted variety, keeping the auxiliary scalar field unramified at that place.

If $l$ independent old classes in $H^1(K,M)$ are genuine first Kummers on the indicated twist over $K'$, then
$$
       \operatorname{mult}_{\rho^\vee}
       \big(B(\Omega)_{\rm free}\otimes_{\mathcal O_{\rm glob}}D\big)
                        \ \ge\ l,                                   \tag{26}
$$
where $\mathcal O_{\rm glob}=\mathbf Z[\zeta]$ acts by the deck. No assumption is made that restriction of the old classes to $\Omega$ is injective, and they need not be independent after that restriction.

Here are the integral details. Let $Z$ be the intersection inside $U$ of the kernels of the translates of $F$. It is saturated and $Q=U/Z$ is an integral lattice of rational type $\rho$. After tensoring the point and geometric division sequences with $\mathbf Z_3$ use the coefficient modules
$$
           \mathcal B(L')=B(L')\otimes_{\mathbf Z}\mathbf Z_3,\qquad
                      \mathcal B(L')\otimes_{\mathcal O} U
$$
and likewise for $Z,Q$. The tensor products with these free lattices preserve the kernel and division sequences. All computations over $\bar K$ use finite sums of tensors, hence continuous cocycles for the finite residual groups. The point module on $U$ is the completed twisted point module by descent and induction, and first classes of old representatives are the constant-coordinate classes by Shapiro. Thus genuine points yield invariant tensors $p_i$ over $\Omega$ with first Kummers $e\alpha_i$.

If (26) fails, the images of these tensors on $Q$ are dependent after rationalization by the invariant tensor dimension formula. Take a relation with coefficients in $\mathcal O$ not all divisible by $\lambda$. Write $p$ for the resulting combination, and $\alpha\ne0$ for the corresponding combination of old classes. Its projection $p_Q$ is torsion. Inertia at $w$ acts trivially on $Q$ and as a deck scalar on the three-primary torsion of $B$. Thus an invariant torsion point on this quotient is killed by $\lambda$. A nonzero such point has nonzero first inertia reading upon division by $\lambda$, since a nontrivial deck scalar minus one divided by $\lambda$ is a unit on $M$. This contradicts the unramified first class of $p_Q$. Hence $p_Q=0$ integrally.

Now $p$ is in the tensor with $Z$, and a geometric division can be taken there. Its first cocycle has zero image by $\bar F$. Restricting to the inverse image of $H$ in the absolute Galois group makes $\bar F$ equivariant on reduction, so the old class $\alpha$ restricts to zero. But restriction to this inverse image is injective on $H^1(K,M)$. In fact a cocycle and the action on $M$ together factor through a finite three-group inside the semidirect product of $M$ by its action group. The inverse image of $H$ surjects onto every such quotient: the kernel over $\Omega$ is included and the quotient by its image follows from property 1. This proves the injection and the contradiction.

For the exchanged scalar of §21 this demands all the copies in (26) on a specified type not fixed under conjugate duality. Thus the individually signed parity switches of §§1 and 12 cannot by themselves supply even the first required type there. With the numerical inputs of VII (earlier note `7.tex#L155`) and VIII (earlier note `8.tex#L2630`), (26) is also a necessary vanishing-order bound for the corresponding summand. It is a point-lattice necessity before invoking those inputs. This gives no uniform forced vanishing on an unsigned type.


## 23. Removing the fresh-place condition and locating the lost scalar

A refinement of §22 controls the possible torsion error when no auxiliary prime is available. Continue with the same auxiliary groups. Use additive $\mathbf F_3$ characters for cubic characters, identifying a multiplicative scalar $z\in\mu_3$ with $(z-1)/\lambda$ on reduction. Define
$$
                \phi_{\rm av}=[\Gamma:P]^{-1}
                              \operatorname{Cor}_P^\Gamma\phi .
$$
For a scalar this is the normalized norm character, by the compatibility of Kummer theory with corestriction.

The single quotient $Q$ of §22 can be chosen with the following additional properties. Write $q$ for the image of the reduced constant in $\bar Q$.

* The fixed subspace of $\bar Q$ is the one line spanned by $q$.
* Suppose a lift $q'\in Q/\lambda^2 Q$ of $q$ transforms under $\Gamma$ by a scalar character $1+\lambda\psi$. Then necessarily $\psi=\phi_{\rm av}$. If no active $A_6$ tensor step occurs in the construction, this also implies $\phi=\psi|_P$.
* The subgroup $H$ of §22 has image of index prime to three under every quotient map from $\Gamma$ to a group with no section isomorphic to $A_6$.

Here are details of the refined construction. Use quotients $U\twoheadrightarrow Q$ with irreducible rationalization and retain a functional on $Q$ with the $H$-properties of §22. The third assertion follows along the same induction. Projection to a subgroup containing $P$ costs an index prime to three, even on every image. At a quotient step the preimage subgroup contains the kernel, so one can pass to the image modulo that kernel. At an $A_6$ step the only additional restriction uses the normalizer of the point stabilizers. Each simple $A_6$ factor has trivial image in the indicated target, so this last restriction costs nothing in the image. Here exclusion of an $A_6$ section means no subgroup having a quotient $A_6$. It is inherited by subgroups and quotients, and automatic for solvable groups.

For the normal-radical steps use the quotients of §22. At any projection to $\Gamma_0\supset P$ followed by induction of the obtained simple quotient $Q_0$, use $\operatorname{Ind}_{\Gamma_0}^\Gamma Q_0$ integrally, with a functional supported at the identity coset. Invariants on reduction correspond bijectively by evaluation there. A lifted character $\psi$ restricts to the lifted character there, and transitivity of corestriction gives the asserted formula. The same holds when a global character is removed and restored by twisting. At a normal quotient where $\phi$ descends from the quotient Sylow subgroup the normalized transfer descends as well. Indeed it can be computed using the orbits on the cosets. This applies when the kernel is contained in $P$, or more generally by first passing from $P$ to the product with a normal kernel on whose intersection with $P$ the character is trivial.

For the $A_5$ tensor step the quotient is as in §22, now using $L\otimes Q_0$ at the tensor stage. On reduction the invariant line under the product $N$ on the first factor is the constant line and is fixed by the larger group, so the first assertion follows inductively. If there is an active coordinate, no lift of the specified type exists. Indeed $\psi$ kills the perfect $N$, whereas on the distinguished $A_4$-coset coordinate a three-cycle acts by a nontrivial cube root and preserves that coordinate. The constant has a unit coefficient there. For no active coordinates take the ordinary group quotient as before.

For $A_6$ use the same chosen six-letter types and $\Gamma_0$ as in §13. There is a direct integral tensor quotient which is convenient here. Write $L$ for the tensor of the ordinary **root lattices**, the six-coordinate sum-zero sublattices, on the active factors. On inactive factors use the unit lattice with trivial action. The group $\Gamma_0$ acts on $L$ by transporting the six point stabilizers in each chosen type and permuting like factors. This extends the required $N$-action. In one active factor take the eigenvector
$$
          w_a=(1,\zeta,\zeta^2,0,0,0)
$$
after ordering each triple and choosing the orientation to give $\phi|_{P_a}$. The tensor $w$ of these vectors spans the unique such line on $P\cap N$. Hence $P$ acts on it by a character $\delta$. With $\bar P=PN/N$, put $\psi_0=\phi/\delta$ in multiplicative notation, a character of $\bar P$. There is an integral surjection
$$
       \operatorname{Ind}_P^{\Gamma_0}\phi
             \ \longrightarrow\
              L\otimes \operatorname{Ind}_{\bar P}^{\Gamma_0/N}\psi_0,
               \qquad e_P\longmapsto w\otimes e_{\bar P}.
$$
The translates of each $w_a$ generate the root lattice by the double-transposition difference in §11, proving surjectivity on each outer coset. On reduction the sum on each active inner fibre maps to twenty times the six-coordinate constant, since a label is in the selected triple on twenty of the forty cosets. This constant lies in the reduced root lattice. Continue with $L\otimes Q_0$, using the inductive quotient for $\psi_0$. Invariants under $N$ on the first factor give the single constant tensor, including modulo $\lambda^2$ since $6=0$ there. This follows directly from transitivity on the six coordinates and the split underlying inclusion of the root lattice in the coordinate lattice. The tensor constant is preserved by all transports. The required functional is evaluation at a distinguished label in each factor, normalized for the nonzero scalar in the image of the constant, tensored with the inductive functional. Use the same normalizer of the distinguished stabilizers as in §13. The orbit of the nonzero functional spans the irreducible dual, as required in §22.

Here $\operatorname{Cor}_P^{\Gamma_0}\delta=0$ in additive notation. Indeed in each active factor $N_{N_a}(P_a)/P_a$ is cyclic of order four with unique element of order two. Choose its representative inverting both three-cycles and take the product $s$ on all active factors. The coset of $s$ modulo $P\cap N$ is fixed under $P$ by uniqueness and permutation of the factors. Thus $s$ normalizes $P$. It takes the eigenvector tensor to a scalar times its coefficient conjugate, so conjugates $\delta$ to $\delta^{-1}$. Transfer is unchanged by inner conjugation and therefore zero on this character. Also $\psi$ of a lift kills $N$ and the lifted vector must be in the single constant tensor on $L$ modulo $\lambda^2$. It follows that $\psi$ is the lift character on $Q_0$, proving its formula by normalized transfer. If one has prescribed a reversing $c$ in §22, the tensor construction remains signed. The chosen eigenline is preserved by semilinear $c$, so $\delta$ is inverted and the quotient character retains the required sign.


### The arithmetic error term without a gauge

In §22 one can allow any image on $M$ with no $A_6$ section. For a cocycle together with that action, the finite image has abelian kernel over the action image and still has no $A_6$ section. The inverse image of $H$ maps to a subgroup of index prime to three of this finite image, by the last property and inclusion of the kernel over $\Omega$. Restriction is then injective on the required cohomology by corestriction.

Let $j$ be the induced cohomology map using $m\mapsto m\otimes q$ on the residual modules. It is injective by the same argument, since over the inverse image of $H$ it has a left inverse from the reduced functional. Let $T_Q$ be the image of first Kummers from the invariant point torsion on the tensor with $Q$. Given an $l$-dimensional space $D_{\rm old}$ of old classes genuine on the moving twist, the argument of (26), now keeping the torsion error, shows that
$$
       \operatorname{mult}_{\rho^\vee} B(\Omega)_D
         \ \ge\ l-\dim\big(j(D_{\rm old})\cap T_Q\big) .             \tag{27}
$$
Here the completed tensor point notation is exactly that of (26). The projected points have Kummers $j(D_{\rm old})$. On taking invariants the projected module is finitely generated over $\mathcal O$, and its free quotient modulo $\lambda$ has dimension the indicated multiplicity. This proves (27) directly. If the residual action is a three-group, the torsion error is at most $\dim M$, by a filtration of $M$ with constant one-dimensional factors and the uniqueness of the fixed line in $\bar Q$.

For an Eisenstein elliptic curve with constant kernel $M=\mathbf F_3$, the ambiguity is at most one and can be located much more precisely. Write $\beta$ for the first torsion Kummer of its generator, with the chosen identification with $\mathbf F_3$. Equivalently its action on the rank-one $\lambda$-adic Tate lattice modulo $\lambda^2$ is $1+\lambda\beta$. Put
$$
              b=\beta+\phi_{\rm av},
$$
inflating the second character to the ground field. When $b\ne0$ the ambiguity in (27) is contained in $j(\langle b\rangle)$. In particular all the $l$ copies are necessary if $b$ is outside the prescribed subspace.

Indeed the only invariant first-kernel line on the tensor is spanned by $q$. If its torsion Kummer is $j(\alpha)$, choose a lift over the second kernel making this an equality of cocycles by adjusting a coboundary. In a Tate basis this says that $q$ lifts modulo $\lambda^2$ on the coefficient lattice with character $1+\lambda(\alpha-\beta)$. The difference character factors through $\Gamma$ because the coefficient action does, and the preceding calculation gives $\alpha=b$. In particular higher invariant torsion would imply $b=0$ by making this Kummer zero. Thus if $b\ne0$ no higher torsion occurs and there is no other possible ambiguity.

If no active $A_6$ step occurred, even for $b=0$ the full lower bound $l$ holds for old classes independent modulo first torsion Kummers **on the moving twist itself**. Any nonzero projected ambiguity would either give a lift as above or involve higher invariant torsion which also gives such a lift. It follows that $\phi$ extends to $\Gamma$. In that case one can use the one-dimensional global character itself for the quotient, by the normalized map of the induced module onto that character. A torsion ambiguity on this quotient restricts to a torsion ambiguity on the moving twist and is excluded by assumption. Equivalently the moving scalar descends and the old classes descend by the prime-to-three degree.

In the exchanged situation of §21, the scalar reference is signed, so $\beta$ and the normalized transfer of $\theta$ are negated by $c$, while $\xi$ is fixed. The character $b=\beta+\theta_{\rm av}+\xi$ is never zero. In particular to realize the ratio character $\xi$ itself one must supply a point in the indicated unsigned Artin type unless $\beta+\theta_{\rm av}=0$. A fresh reference place as in §22 excludes this exceptional equality. For any two independent old characters one unsigned copy is necessary even without a fresh place or any normalized norm restriction.


## 24. A positive exception modulo torsion, with three conjugate sextic covers

The torsion qualification in §§21–23 has a real effect. There is a construction for one old exchanged ratio in which the **entire remaining first cocycle** is supported on individually signed, multiplicity-one rational representations, after subtracting a genuine torsion Kummer. The construction will be on
$$
       G=A_6^3\rtimes C_3,\qquad
       P_G=P^3\rtimes C_3,\qquad P=\langle(123),(456)\rangle ,
$$
where the last $C_3$ rotates the three factors and carries the old character $\xi$. Use the indicated first-coordinate character $\theta$ on $P$ and let $\theta_0$ on $P_G$ be the product of the three copies, trivial on the rotation. Take the negative action to be conjugation by the product of three copies of $(23)(45)$, fixing the rotation. This reverses $\theta_0$ but fixes $\xi$. The field degree at the positive Sylow level will be $40^3$, prime to three.

First record a finite lattice calculation for
$$
          U=\operatorname{Ind}_P^{A_6}\theta,\qquad
          \mathcal D=\mathbf Z_3[\zeta,\sqrt5].
$$
Work over $\mathcal D$ and let $e$ denote the reduced constant as usual. For $s=5,9,10,8,8'$ write $p_s$ for the rational projector, $\Lambda_s=p_s U$ and $q_s=p_s(e)\in\Lambda_s/\lambda\Lambda_s$, meaning the map on reduction to this image lattice. We have

* $3p_s U\subset U$,
* $q_s$ is the reduction in $\Lambda_s$ of a vector in $U\cap p_s U_{\rm rat}$,
* $q_s$ lifts to an $A_6$-invariant vector modulo $\lambda^2$ in $\Lambda_s$.

Here is a reproducible small linear algebra verification. Use the forty coset representatives $g_i$ of $A_6/P$, with $P$ on the right, and the character $\chi_s$ of the type. For the two eight-dimensional types use twice the character, namely values $16,0,-2,-2,0,1\pm\sqrt5$ on identity, involutions, the two types of elements of order three, order four and the two classes of order five, exchanging signs on those last classes. Take one class to contain $(12345)$. For $5,9,10$ use the ordinary characters from §17. The following matrix is the projector up to the central character factor $s/360$ or $s/720$ respectively:
$$
             M_{ij}=\sum_{p\in P}\chi_s(g_i p g_j^{-1})\,\theta(p).
$$
In this formula $\chi_s$ includes the stated doubling where applicable. The choice of the inverse convention exchanges the two orientations and has no effect. Perform row elimination over the valuation ring on $M$ with the following normalization, leaving the columns in their original order.

* At each step choose a nonzero entry of minimum $\lambda$-valuation among remaining rows and nonpivot columns. Exchange its row with the next row. Record the valuation, divide that row by its pivot, and clear that column in every other row.
* Stop at rank $s$ and let $D_s$ consist of the nonzero rows. The rational rank is already known from the character decomposition. The pivot columns $J$ of $D_s$ are an identity matrix. Thus $D_s$ is an integral coordinate map onto $\Lambda_s$ and its conjugate transpose parametrizes the full intersection lattice in the pure subspace.
* Put $q=D_s\mathbf1$, $B=D_sD_s^\dagger$. In these coordinates use the matrices $A_g=D_s\,g\,I_J-I$, where $I_J$ includes by the pivot columns and $g$ acts monomially on the original cosets. Vertically concatenate $A_g$ for $g=(123),(456),(345)$ to obtain $A$. These elements generate $A_6$. Take the following ranks over $\mathbf F_9$:
$$
\begin{array}{c|c|c|cc|cc}
s&\text{pivot valuations}&\bar q\ne0&
 \operatorname{rk}B&\operatorname{rk}[B,q]&
 \operatorname{rk}A&\operatorname{rk}[A,Aq/\lambda]\\ \hline
5&2^4,4&1&1&1&4&4\\
9&0^9&0&9&9&9&9\\
10&2^{10}&0&0&0&10&10\\
8&2^7,4&1&1&1&7&7\\
8'&2^7,4&1&1&1&7&7
\end{array}
$$
Superscripts in the second column are repetition counts. I obtained these entries by direct elimination, working initially modulo $3^{10}$ in the basis $1,\sqrt5,\lambda,\sqrt5\lambda$ with $\lambda^2=-3$. One can also use the exact number field. The unused rows retain the original precision since each row division uses a pivot of minimal valuation and clearing multiplies its uncertainty by at least that pivot valuation. The pivot rows retain precision at least sixteen in $\lambda$-units, more than needed. The minimum recorded valuation proves the first assertion using the central factor. The two rank equalities are precisely solvability of $Bz=q$ on reduction and of $A z=-Aq/\lambda$ on reduction. These give the two further assertions.


### The diagonal quotient

Let $U_0=U^{\otimes3}$ with its rotation action, so $U_0=\operatorname{Ind}_{P_G}^G\theta_0$. Put $W$ equal to the intersection of $U_0$ with the sum of the rational subspaces whose three labels are not all equal. Write
$$
               Q=U_0/W\ \subseteq\ \bigoplus_s\Lambda_s^{\otimes3}
$$
via the projections onto constant triples. The lattice on the right times $3$ is contained in $Q$ since on one of the three tensor positions one can first apply the integral operator $3p_s$. A tensor in the $s$ summand having even one factor in $U\cap p_s U_{\rm rat}$ belongs to $Q$ by lifting its other two factors freely.

Let $e_s\in\Lambda_s$ be the projection of one integral lift of the constant of $U$. Choose $w_s\in\Lambda_s$ lifting the same residue invariantly modulo $\lambda^2$, and $x_s$ in the pure intersection lifting that residue, as just proved. Set $w=\sum_s w_s^{\otimes3}$. Then
$$
     w\in Q,\qquad w\equiv\sum_s e_s^{\otimes3}\pmod{\lambda Q},
                   \qquad (g-1)w\in\lambda^2 Q\quad(g\in G).          \tag{28}
$$
For the first two assertions expand $w_s^{\otimes3}-e_s^{\otimes3}$ around $x_s$ in both products. Terms with an $x_s$ factor have a factor of $\lambda$ and the remaining tensor lies in $Q$ as above. Terms without one have a factor $\lambda^3$ and therefore also lie in $\lambda Q$. For the last assertion the rotation fixes $w$. When a single $A_6$ factor acts, one position changes by a multiple of $\lambda^2$. Expand the other two around $x_s$. Terms without an $x_s$ now have a factor $\lambda^4$ and all terms belong to $\lambda^2 Q$.

Now twist by $\xi$. In $U_\xi=U_0\otimes\xi$ the reduced constant $e^{\otimes3}$ is fixed. Take its first torsion boundary $\partial(e^{\otimes3})$ using the extension modulo $\lambda^2$. In the quotient $Q\otimes\xi$ equation (28) says exactly that this boundary is the old cocycle $e^{\otimes3}\xi$ after projection, in the additive convention of §23. Hence
$$
       [e^{\otimes3}\xi]-\partial(e^{\otimes3})
             \ \in\ \operatorname{im}\big(
                H^1(G,\overline{W\otimes\xi})
                         \longrightarrow H^1(G,\bar U_\xi)\big).     \tag{29}
$$
All subspaces with constant or nonconstant triples taken together are defined before adjoining $\sqrt5$, and (29) descends by faithful extension of the residue field. On an elliptic factor with trivial three-torsion action before twisting, the subtracted class is literally the Kummer of a rational torsion point on the induced variety. The remaining class is nonzero: under Shapiro the old class is $\xi|_{P_G}$ while the torsion boundary has the additional nonzero character $\theta_0$.

Every nonconstant word has orbit size three. On such an orbit the rational representation is the irreducible induction of the external tensor from $A_6^3$, by distinctness of its three conjugates. Twisting by $\xi$ does not change its isomorphism class since $\xi$ is trivial on that subgroup. The type is real orthogonal, fixed under conjugate duality, and occurs once. There are forty such types. Thus the old ratio **modulo a first torsion Kummer** admits a signed, multiplicity-one coefficient space even though the raw old cocycle does not. This is a coefficient-space statement and does not yet give point generators with those reductions.


## 25. Arithmetic realization of all forty signed rank requirements in §24

Let $k$ be a number field of degree prime to three, $J/k$ cyclic cubic, and suppose for now that **one place with $k_v=\mathbf Q_3$ splits in $J$**. Put $K=k(\zeta)$, and view the character $\xi$ of $J/k$ also as a character over $K$. The corresponding radical is anti-invariant under the conjugation of $K/k$. Use $E_a:y^2=x^3+a^2/4$ and the Eisenstein first isogeny. Use the individual rank equality in Family VIII (the theorem labelled th:component in the supplied source) as input for the point-rank assertion below.

There exists a degree $8\cdot40^3$ extension $H_0/k$, with $H=H_0(\zeta)$ quadratic over it, and a scalar multiplier over $H_0$, such that the twist over $H$ given by the product of this scalar and the old anti-invariant radical has the following properties.

* The first mark $\xi$ is Selmer, independent of first torsion boundaries.
* In the induced problem over an intermediate $K'/K$ of degree eight, the mark modulo a torsion boundary is supported in the sense of (29) on forty distinct absolute Artin types. The point module contains all forty types. In particular the twist over $H$ has Eisenstein rank at least forty.

Here radicals and order-three descent characters are identified with consistent orientation. Replacing a character by its inverse in the tensor model amounts to dualizing the induced representation. The same rank assertion holds with either convention. A fixed scalar factor from $k$ can be absorbed into the multiplier.

### Realization of the extension

Take $k'/k$ totally imaginary of degree eight split at all places over three, using weak approximation for a monic polynomial and an Eisenstein condition elsewhere. Then $\zeta\notin k'$ by the chosen completion. Write $K'=k'(\zeta)$ and $J'=Jk'$. At seven of the eight copies of $v$, label the three places in $J'$ cyclically, and prescribe the seven distinct nonzero binary triples. Choose $d\in J'^\times$ by approximation with local cube class $3$ at entries equal to one, and cube class $1$ at entries equal to zero. Prescribe cube class $1$ at all remaining places over three and all places over finite ramification of $J'/k'$ away from three.

Construct one sextic with splitting group $A_6$ over $J'$ whose local permutation algebras at these places are those of
$$
                     X(X^2+3)(X^3-d).
$$
This displayed polynomial is separable for generic such $d$ and its discriminant is a square. Here one uses the **proof** of [Klüners–Malle, Theorem 3](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/75F226702791F692154D9BE954D08F0C/S1461157000000851a.pdf/database_for_field_extensions_of_the_rationals.pdf#page=3), applying Mestre's construction to the degree-seven polynomial obtained by adding a distinct rational root. One may first take a generic primitive element of the prescribed étale algebra including this extra copy of $J'$. Over an algebraic closure its seven coordinates vary independently, so one can avoid any exceptional proper closed set of Mestre's construction. For the odd construction $f(X)-t h(X)$ specialize the rational parameter to $t=f(Y)/h(Y)$ and remove the root $Y$. This leaves the regular degree-six action of the point stabilizer. At $Y$ equal to the extra root the other six coordinates give exactly the desired étale algebra. Hilbert irreducibility with approximation near this parameter preserves the listed local actions.

At the entries equal to one the local group is $S_3$ from $\mathbf Q_3(\sqrt[3]3,\zeta)$, with a single three-cycle and an involution of type $(2,2,1,1)$. At other specified places the action factors through the cyclotomic quadratic character. The three conjugate splitting fields over $J'$ are pairwise different by the singleton patterns. They are jointly disjoint by simplicity of $A_6$ (a surjection from two factors to another nonabelian simple group must use just one factor). Thus their compositum $N$ has group $G$ of §24 over $k'$, by the wreath embedding and its order, and $N$ is disjoint from $K'$ because $G^{\rm ab}=C_3$.

Put $L=NK'$, $H=L^{P_G}$, and let $H_0=H^c$, with $c$ acting by the element of $G$ from §24 and the nontrivial automorphism of $K'/k'$. This gives the asserted degrees. Since $c$ inverts $\theta_0$ and fixes $\xi$, the twist with descent character $\phi=\theta_0\xi$ over $H$ is the required product. Indeed the radical for $\theta_0$ is invariant and descends to $H_0$ by restriction and corestriction.

### Local Kummer test

Over $K'$ the full $E_1[3]$ is rational, so the first torsion boundary of the twist is the line of $\phi$. This gives a nonzero boundary globally, independent of $\xi$. At all marked entries equal to one the character $\xi$ vanishes. At all other specified places the local action on $L/K'$ over $J'K'$ is trivial, hence the image in $P_G$ is trivial or cyclic of order three injecting into the rotation. An element of order three above a nontrivial rotation has coordinate sum zero in $P^3$, so $\theta_0$ vanishes there. Thus $\xi$ is locally a torsion boundary at these places.

At any remaining finite place of $H$ the character $\xi$ is unramified. If locally nonzero, Frobenius projects to a nontrivial rotation. Inertia in $P_G$ lies in $P^3$, is tame, and commutes with Frobenius since the residue field contains $\mu_3$. It therefore consists of diagonal triples and $\theta_0$ vanishes on it. This is good reduction for the unramified twist of $E_1$ outside three, where the unramified class is Kummer. This proves the Selmer assertion.


### Parity calculation

Over $J'$ take an arbitrary ordered external tensor $\tau=s_1\boxtimes s_2\boxtimes s_3$ of the five types $5,9,10,8,8'$ of §24. Write $d_i$ for the respective dimensions, $b_i$ for the single-three-cycle traces, and $D=d_1 d_2 d_3$. These types are real orthogonal and each has determinant one by perfectness. The self-dual functional equation for $E_1\otimes\tau$ in the unitary normalization follows by CM induction and Brauer induction from the Hecke equations. This gives meromorphic continuation and the usual local epsilon factors. The rank input identifies the order at the center with the multiplicity of $\tau$ on $E_1(N)$.

At every finite place outside three the local sign is $1$. Indeed $E_1$ has good reduction there, and the two unramified unitary Frobenius characters are inverse to one another, giving $w(\tau)^2=\det(\tau)(-1)=1$. The complex places occur in even number. Over three first use a reference value $w(E_1)^D$ at each place. It holds at all places with only cyclotomic action since $E_1$ is isogenous to its $-3$ twist. These reference values have product one by the eightfold repetition of all ternary completions of $J$.

At a pattern $a=(a_1,a_2,a_3)$ over the chosen place, the decomposition action over $J'$ factors through $S_3$. The standard representation has multiplicity
$$
             m_a=\frac{D-\prod_i b_i^{a_i}d_i^{1-a_i}}3 ,
$$
where the product means selecting $b_i$ for an active factor and $d_i$ otherwise. The trivial and sign characters both give the reference factor. Tensoring $E_1$ with the standard representation gives the same local representation as $E_3\oplus E_9$. This follows by restricting to $\mathbf Q_3(\zeta)$, where the standard representation is the sum of the two opposite cubic characters, and using CM induction. Its sign is $-1$. Indeed $E_n$ is isogenous to the curve of two cubes with parameter $n$ by the $-27$ isogeny and scaling, and $3,9$ have opposite signs at three by the [Birch–Stephens formula recorded in Byeon–Jeong, pp. 1–2](https://www.math.snu.ac.kr/~dhbyeon/41_sums_11_R2_1.pdf#page=2). Their archimedean and other finite factors agree.

Thus the sign change for $a$ is $(-1)^{m_a}$. The three cyclic readings of all seven nonzero patterns give three repetitions of that set, and modulo two
$$
        \sum_{a\ne0}m_a\equiv\prod_i(d_i+b_i)=1 ,
$$
since the respective trace list is $2,0,1,-1,-1$. Hence **all 125 ordered tensor multiplicities are odd**.

For a nonconstant triple, Frobenius reciprocity gives the same multiplicity for the corresponding induced irreducible over $k'$. Adjoining $\zeta$ turns the rational point module over $N$ into the Eisenstein point module over $L$ by scalar extension up to isogeny, since multiplication by $\sqrt{-3}$ interchanges the two eigenspaces of $\operatorname{Gal}(L/N)$. Finally the induced representation from $\phi$ contains each of the forty nonconstant types once. Their positive multiplicities give the stated rank over $H$.

The individual rank input here is used as stated in the supplied preprint. The remaining obstacle exists even granting that input. Statement (29) concerns finite-coefficient cohomology. A point in each rational type need not have the required reductions, and the preimage in (29) need not satisfy the local Kummer conditions on the smaller abelian subvariety without a further argument.


## 26. No splitting assumption on the old character

There is a simpler construction covering **every cyclic cubic $J/k$ whenever $k$ has a completion $\mathbf Q_3$**. The relevant support after torsion subtraction now has twenty distinct types, and all twenty multiplicities are odd simultaneously. The degree $[H_0:k]$ drops to $4\cdot40^3$. The conditions on $E_1$ and on the rank input are those in §25.

First remove the type $9$ in each tensor position. Its projector is integral since $9/360=1/40$. The reduced constant projects to zero there by §24, so the idempotent $(1-p_9)^{\otimes3}$ fixes the reduced constant, the old cocycle, and the cohomology class of its first boundary. It commutes with the rotation and the twist by $\xi$. Project (29) by this idempotent. Only nonconstant words on the four letters $5,10,8,8'$ remain.

Take $[k':k]=4$ with the same approximation requirements as before. Choose just one place over the chosen ternary completion, and take **all** places of $J'$ above this one to be active. Prescribe the sextic local algebras by the single global template
$$
                   (X^3-d)(X^3-8d).
$$
At active places prescribe $d$ in the cube class of $3$. At all other ternary places and all places over ramification of $J'/k'$ away from three prescribe the cube class of one. To ensure three distinct conjugate fields, use an additional finite place splitting completely in $J'K'/k'$ outside these prescriptions, and prescribe a uniformizer at one of its three $J'$-places and cube classes of one at the others. This has the required square discriminant and gives the same disjointness proof by the additional place. The local images of the full compositum over $K'$ at active places are contained in a product of two cyclic groups of order three, coming from $J'K'$ and the cube root of $3$. Indeed the local splitting fields over $J'$ are all exactly the composita with the same splitting field over $k'$. In particular any local element at $H$ with nontrivial rotation has order three, and if there is such an element every element in the kernel of rotation is diagonal by commutation. Thus $\theta_0$ vanishes on the whole local group whenever $\xi$ is nonzero there. This proves the local Selmer assertion just as in §25, including the case where $J$ ramifies over three.

The active local three-cycle is now a **double** three-cycle in each coordinate. The sign change for the standard representation is still $-1$ at each active completion. Indeed the cubic cyclic base extension, if present, preserves the $S_3$ image by disjointness. It preserves the local sign of the symplectic determinant-one representation $V=E_3\oplus E_9$ in unitary normalization. By induction the base-changed sign is the sign of $V$ times the signs of its cubic twists by the two opposite characters. The induction constant to the fourth power is one by duality. These two twisted signs have product one by the same duality, since the cubic characters are trivial on $-1$.

The traces of a double three-cycle on the four letters are respectively $-1,1,-1,-1$, **all odd**. Every nonconstant word has even dimension because the only odd-dimensional letter is $5$. Thus the multiplicity of the local standard representation is odd at each of the one or three active completions for every required word. The reference factors again have product one. This proves simultaneous oddness of all twenty multiplicities by the rank input.

As before the support of the old class is a finite-coefficient statement, and its realization by an integral point is a separate question.


## 27. The least possible signed support is eleven types

The twenty types in §26 can be cut to eleven. This is optimal for support by entire simple summands in this representation. Use $\mathcal B=\{5,8,8'\}$, so the four letters are $\mathcal B\cup\{10\}$. Retain in the supporting sublattice precisely these three-letter words:

* nonconstant words on $\mathcal B$,
* a permutation of $(s,s,10)$ for $s\in\mathcal B$.

These are $24+9=33$ words in eleven rotation orbits. They are stable as a set under the unramified coefficient conjugation. Each has odd rank multiplicity under §26.

Here are two more matrix checks for the proof, with the notation and elimination of §24. Define $D$ by stacking the three $D_s$ for $s\in\mathcal B$, and let $B_s=D_s D_s^\dagger$. For $g$ one of the same three generators write $A_{s,g}=D_s g I_{J_s}-I$. All $A_{s,g}B_s$ are divisible by $\lambda$. Use $21$ unknowns $z=(z_s)$ over $\mathbf F_9$ and the reduced equations
$$
          D^\dagger z=\mathbf1,\qquad
          \frac{A_{s,g} B_s}{\lambda} z_s=0\quad(s,g).
$$
The $103$ equations have rank $13$ and augmented rank $13$. Thus there are $w_s=D_s^\dagger\widetilde z_s$ in the pure intersection lattices such that
$$
         \sum_{s\in\mathcal B}w_s\equiv\mathbf1\bmod\lambda U,\qquad
         (g-1)w_s\in\lambda^2\Lambda_s \quad\text{for all }g.           \tag{30}
$$
The second check uses every pair $s,t$ of distinct letters in the four-letter alphabet. Apply the row elimination of §24 to the vertical stack of $D_s,D_t$ in place of the initial character matrix. From its independent rows form the same $A,q$. The reduced ranks of $A$ and $[A,Aq/\lambda]$ are
$$
\begin{array}{c|rr}
(s,t)&\operatorname{rk} A&\operatorname{rk}[A,Aq/\lambda]\\\hline
(5,10)&14&15\\
(5,8),(5,8')&11&12\\
(10,8),(10,8')&17&18\\
(8,8')&14&15
\end{array}
$$
Thus the projected constant in the simultaneous two-type image lattice never has an invariant lift modulo $\lambda^2$.

For sufficiency put $w=\sum_s w_s$, work first in the untwisted module, and take the quotient by the indicated supporting sublattice. The projection of $w^{\otimes3}$ is the sum of $w_s^{\otimes3}$. When one group factor acts on one such summand, the difference divided by $\lambda^2$ is integral in this quotient. Indeed lift that position freely from $\Lambda_s$ using (30), and keep the other two pure factors $w_s$. The only word in the quotient with these two specified labels is $(s,s,s)$. Rotation fixes the sum. This proves the analogue of (28), hence (29) with the smaller support.

For minimality work on restriction to $A_6^3$. If (29) holds, the projected reduced constant must have an invariant lift modulo $\lambda^2$ in the quotient, since the old character vanishes on this subgroup. Suppose the quotient retains two words with prescribed labels $s,t\in\mathcal B$ in two of the positions and different letters in the remaining position. The image on that pair is the tensor product of $\Lambda_s,\Lambda_t$ and the simultaneous two-letter image lattice in the remaining position. Apply functionals taking the nonzero reduced constants of the two fixed factors to one. The result contradicts the second matrix check above.

There are $3\cdot 3^2=27$ such lines of four words each. A word entirely on $\mathcal B$ uses three lines, and a word with just one $10$ uses one. In a signed-only support every constant word lies in the quotient, since on the constant tensor the rotation extension is twisted by the nontrivial $\xi$ and is not self-dual. In particular the three required constant words on $\mathcal B$ consume nine lines. Therefore at most $3+18=21$ of the $27+27=54$ words of these two sorts can be in the quotient. This proves the lower bound of $33$ supporting words.

A caution about the remaining step is especially concrete here. Taking $w^{\otimes3}$ as the lift in the torsion boundary, the resulting difference cocycle in (29) projects to the **zero cocycle** in the reduction of the direct sum of the individual ordered tensor image lattices, by (30). The nonzero class is carried entirely by the failure of this rational splitting to respect the integral lattice. Knowing the dimensions of all individual point spaces is therefore insufficient for this calculation.


## 28. Local inertia restores the unsigned rank requirement

The arithmetic construction in §26 has a further necessary condition that is **invisible in the support calculation**. At the auxiliary split place used there to separate the conjugate fields, inertia is generated by a double three-cycle in just one factor of $A_6^3$. For this choice, if the marked point exists, each of the three unsigned diagonal types
$$
                        s^{\otimes3}\otimes\xi,\quad s=5,8,8'          \tag{31}
$$
must also contribute a point. Here $s^{\otimes3}$ has the ordinary cyclic permutation on the tensor factors. The point types and their duals are identified according to the convention for the twist. A single three-cycle instead of the double one still forces the two eight-dimensional labels. The assertion is unconditional and uses no analytic input.

Here are the details with $\lambda=\sqrt{-3}$, over the coefficient ring $\mathcal D$ of §24 and base field $K'$ of §25. Write $U^*=U^{\otimes3}\otimes\xi$ (the asterisk here means this twist), and for one of the three labels take the integral exact sequence
$$
             0\longrightarrow Y\longrightarrow U^*
                 \xrightarrow{p} B=\Lambda_s^{\otimes3}\otimes\xi
                    \longrightarrow0 .
$$
Surjectivity follows by tensoring the individual image maps. Write $T_Z=T_3 E_1\otimes_{\mathbf Z_3[\zeta]} Z$, $V_Z=T_Z[1/3]$ and $\bar Z=T_Z/\lambda$. The rationality of $E_1[3]$ trivializes the Tate factor modulo $\lambda^2$. The first global invariants $\bar B^{G_{K'}}$ are the single line of $q=q_s^{\otimes3}$ by §24, and are hit by the constant in $\bar U^*$. Its boundary in $H^1(K',\bar B)$ is the old cocycle $\xi q$ in the additive convention of §23. This follows from the lift in (30) and rotation symmetry. It is nonzero because restriction to $A_6^3$ forces any potential cobounding vector to lie in the line of $q$, fixed by rotation. Consequently $(V_B/T_B)^{G_{K'}}$ is killed by $\lambda$. No invariant element of order $\lambda^2$ can lift this line.

Suppose the old class is genuinely Kummer. Subtract the actual torsion point as in (29) and take the full three-adic Kummer of the resulting point,
$$
                        f\in H^1(K',T_{U^*}).
$$
The projection $p(f)$ reduces to zero modulo $\lambda$. If the indicated unsigned rational type contributes no point, then $p(f)$ vanishes rationally by restricting to the splitting field and projecting the rational point module there. Indeed restriction has a left inverse up to a nonzero integer and the Kummer map on restriction is componentwise. Hence $p(f)$ belongs to the torsion of $H^1(K',T_B)$, which comes from $(V_B/T_B)^{G_{K'}}$. This torsion is killed by $\lambda$, so its intersection with $\lambda H^1(K',T_B)$ is zero. We deduce $p(f)=0$ and obtain a lift $f_Y\in H^1(K',T_Y)$. Its first reduction is unique in cohomology by the surjection on first invariants above.

Let $h$ generate the specified local inertia image, acting in the first factor, and let $N_h=1+h+h^2$. The restriction of $f_Y$ to inertia is rationally zero. Indeed at a finite place away from three the three-adic completion of the local point group is finite, and $V_Y\to V_{U^*}$ splits rationally by the representation decomposition. On the kernel of the inertia action on the finite group the integral class therefore vanishes, since there the coefficients have trivial inertia action and the target lattice is torsion-free. Thus its value on $h$ must be represented by a vector of $Y$ killed by $N_h$.

To test that condition take $a=w^{\otimes3}$ from (30), whose image is $x=w_s^{\otimes3}$. A representative of the reduced lift on $h$, up to the common choice of sign, is the reduction of
$$
               u=\frac{(h-1)a}{\lambda}-\lambda z,\qquad
                      p(z)=\frac{(h-1)x}{\lambda^2}.
$$
Such a representative can be taken for all group elements by subtracting the old cocycle as in (29), since on the quotient its reduction is identically zero and $\bar Y\to\bar U^*$ is injective. Coboundaries do not change the norm test. If $u+\lambda y$ is killed by $N_h$ for some $y\in Y$, then $z-y$ is killed by $N_h$. This forces
$$
               \frac{(h-1)w_s}{\lambda^2}
                     \in p_s(\ker(N_h:U\to U)),                      \tag{32}
$$
by applying functionals taking each of the two remaining primitive factors to one.

The following short residual check contradicts (32). Use a matrix $C_h$ with columns $(h-1)e_j$ on the nonfixed orbits of cosets, $e_j$ on fixed cosets having nontrivial scalar, and zero on the other fixed cosets. These columns generate $\ker N_h$ by the cyclic orbit description. For the matrix $D_s C_h$ and its augmentation by $D_s(h-1)w_s/\lambda^2$ the reduced ranks are
$$
\begin{array}{c|cc|cc}
 &\multicolumn{2}{c|}{h=(123)}
 &\multicolumn{2}{c}{h=(123)(456)}\\
s&\mathrm{rank}&\mathrm{augmented}&\mathrm{rank}&\mathrm{augmented}\\\hline
5&2&2&3&4\\
8&5&6&5&6\\
8'&5&6&5&6
\end{array}
$$
For replication, choose the solution in §27 by clearing columns in order and setting the nonpivot variables to zero, then lift the finite-field coordinates using the digits $0,1,2$. The rank gap is also independent of the possible choice. Two invariant lifts in $\Lambda_s$ of the same residue modulo $\lambda^2$ differ by $\lambda$ times a scalar multiple of $q_s$ modulo $\lambda^2$ because the invariant line is unique. After division in (32) a change of lift adds on reduction only a vector in the image of $h-1$ on $\Lambda_s$, already contained in the test image.

In particular at the auxiliary place in §26 **the smaller signed preimage in (29) cannot itself be locally Kummer on its subvariety**. The argument above only used an actual global point to obtain an integral local lift with zero unsigned projection. A Kummer lift from any subvariety omitting this unsigned summand would give the same contradiction directly. Thus (29) removes the unsigned requirement in finite-coefficient cohomology alone. In the actual arithmetic family the local lift forces an additional point with nonzero unsigned projection. This corrects any inference from §§24–27 that the signed rank supply by itself might account for all required point types.


## 29. A family with local Kummer lifts on the signed subvariety

The local obstruction of §28 can be avoided while keeping the simultaneous signs of §26. Here is a stronger arithmetic conclusion for every cyclic cubic $J/k$ with $k$ as in §26. There is a prime-to-three extension of the base and a construction as in §26 in which **the nonzero global residual mark after torsion subtraction lifts to the first Selmer group of the signed subvariety on twenty types**. In particular the lift is locally Kummer there, including at three. All twenty types have odd point multiplicity under the same rank input. The argument below does not assert the existence of a global point in this new Selmer class.

### Restricting all new ramification

Choose $d\in k^\times$ in the cube class of $3$ at one fixed place with completion $\mathbf Q_3$ and in the trivial local class at the other places over three and at places of ramification of $J/k$ outside three. There is no restriction on its new prime support. Use the same square-discriminant sextic template $(X^3-d)(X^3-8d)$ over $J$, now with this single $d$ from $k$. Take a regular $A_6$ cover over $J(t)$ giving the template at $t=0$ by the lifting construction of §25. Precompose with $t\mapsto at$ for generic $a\in J^\times$, first moving the infinity point off the branch set by a rational linear fractional transformation fixing zero. The three conjugate branch sets are disjoint for generic $a$, since the three conjugate coordinates of $a$ vary independently geometrically and all branch values are finite and nonzero. Thus the three conjugate covers are geometrically disjoint by simplicity. Their compositum over $k(t)$, including $J$, has the desired wreath group $G$. It is independent of $k(\zeta)$.

Write $B(t)$ for the monic squarefree polynomial over $k$ of all finite branch points, $b=\deg B$. Choose a finite set $S$ of finite places containing those over $2,3,5$, all ramification in $Jk(\zeta)/k$, the support of $d$, and the exceptions to good reduction of the covers and of the branch set, including nonunits among branch values or their differences. We construct $k'=k(t_0)$ of **odd degree prime to three**, split completely at $S$, such that all the following hold.

* The specialized group is still $G$, with the same quadratic independence.
* At every place over $S$, the local permutation algebras of the three conjugate covers are precisely the original ones at $t=0$ after base change.
* Away from $S$, the specialized compositum is unramified over $k'$.

In particular the extra split place with isolated three-cycle inertia in §26 is no longer used.

Take $m=60$ (a multiple of the exponent of $A_6$) and an arbitrarily large odd $n$ prime to three with $n>1+m(2b-1)$ and $n>2b$. Use a root $t_0$ of the monic polynomial
$$
              P(t)=t Q(t)^m+B(t)+B(t)^2R(t),
$$
where $\deg Q<2b$ and $R$ is monic of degree $n-2b$, with coefficients integral outside $S$. At each place in $S$ take a desired monic $P_v$ with $n$ distinct roots very close to zero. For the next step take $n\equiv1\bmod m$. Then $P_v(\alpha)/\alpha$ is an $m$-th power for every branch value $\alpha$, since it is arbitrarily close to $\alpha^{n-1}$. Choose the roots compatibly in the local étale algebra of $B$. They are units in the sense of being invertible in that algebra. The equation $tQ^m=P_v-B$ modulo $B^2$ therefore has a solution by simple-root lifting in that local étale algebra with a square-zero ideal. Take the representative of degree less than $2b$ and define the local monic $R$ by division. Approximation of these coefficients preserves the required local roots and splitting data.

The generic incidence of a root of $P$ with its coefficients is purely transcendental over $k(t)$, since the constant coefficient of $R$ is determined linearly where $B(t)\ne0$. There is no component at a zero of $B$ since $Q$ is generic and the branch values are nonzero. The root incidence is thus integral of generic degree $n$, and the desired full field degree after adjoining the specialized cover and the quadratic field holds generically on it. To retain these properties with integrality outside $S$, apply ordinary Hilbert irreducibility first to the normal closure over the coefficient space. At one full specialization choose fresh unramified primes realizing every conjugacy class of its group by Chebotarev, away from the exceptional locus, and impose the corresponding finite congruences on the coefficients. For clarity, spread out the finite étale Galois cover of a nonempty open of the coefficient space. At each such prime the Frobenius conjugacy class is determined by the reduction of the base point. Any subgroup meeting every conjugacy class is the full group by the derangement lemma on cosets. Ordinary approximation by $S$-integers now gives all the requirements simultaneously.

Outside $S$ a root of $P$ is integral. In a maximal unramified extension of the local field, if the root meets a branch value $\alpha$, then $Q(\alpha)$ has positive valuation and $P'(\alpha)\equiv B'(\alpha)$ is a unit. Thus
$$
              v(t_0-\alpha)=v(P(\alpha))=m\,v(Q(\alpha)).
$$
The [specialization inertia theorem](https://www.numdam.org/item/ASENS_2018__51_1_143_0.pdf#page=37) gives trivial specialized inertia. Equivalently, at a good prime this follows in the strict local coordinates from tame ramification by taking a root of $t-\alpha$ of degree the inertia order. This argument is uniform after base extension because the exclusions at $S$ give a tame cover with disjoint branch sections after unramified localization. This proves the three claims.

With $K'=k'(\zeta)$ and $J'=Jk'$ use the fields $H,H_0$ of §25. Over $K'$ at a place in $S$, the local image is contained in $C_3^2$, coming from the original $J$ and $\sqrt[3]d$. On the subgroup over $J'$ any nontrivial image consists of simultaneous double three-cycles in the three factors. At every place over three other than the chosen one all three factors act through the cyclotomic character before adjoining $\zeta$. The original Selmer test for $\xi$ applies. In the parity calculation for the twenty types, every tensor has even dimension and determinant one. This makes **all** reference signs and all archimedean factors trivial, without an even-degree auxiliary extension. At the chosen completion there are $n$ copies, and each contributes one or three active places of $J'$ with the odd standard multiplicities in §26. Hence the twenty point multiplicities are still odd with the rank input.


### The local torsion lift on the twenty types

Put $U'=(1-p_9)U$. Write $W$ for the intersection lattice of the twenty nonconstant types in $(U')^{\otimes3}$ and $Q_0=(U')^{\otimes3}/W$. These are the untwisted lattices until the final boundary is taken. The signed abelian subvariety meant here is the rational factor of the induced variety on these types, taken with its **intersection** Tate lattice. It exists since the corresponding sum of rational projectors is Galois invariant on the coefficient labels and the induced variety carries the group-module endomorphisms up to isogeny. Equivalently take a multiple clearing the denominators of that rational idempotent and use the image subvariety. Its Tate module is saturated by the quotient exact sequence, hence is the indicated intersection. The unramified coefficient extension in the calculations descends by faithful flatness.

In the quotient $Q_0$ an element of the diagonal tensor sum with even one pure intersection factor in each component is integral, and $3$ times the entire direct sum of image lattices is integral, as in §24. Write $w=\sum_{s\in\mathcal B}w_s$ of (30), so $w^{\otimes3}$ is a lift of the reduced constant and its projection to $Q_0$ is invariant modulo $\lambda^2$. This last assertion follows by isolating the changed position with the other two pure factors. In the twist by $\xi$, use this particular lift for the torsion boundary. The cocycle
$$
                      c=\xi\bar w^{\otimes3}-\partial(\bar w^{\otimes3})
$$
then has values literally in $\overline{W\otimes\xi}$. Denote this class on the subvariety by $c_W$. It is nonzero already after mapping to the ambient first cohomology by Shapiro. At primes outside $S$ the entire action is unramified with good reduction, so the class is locally Kummer.

At a place in $S$ with nontrivial image in the kernel of rotation, conjugate the local subgroup to one generated by
$$
                          (h,h,h),\qquad h=(123)(456),
$$
possibly together with the pure rotation $r$. Indeed a lift of a rotation of order three can be made pure by conjugating separately on the three factors. Its centralizer in the base group is diagonal. If there is no rotation, the three double three-cycles can be conjugated independently. In the case of trivial kernel the subgroup is trivial or conjugate to pure rotation, where $c$ vanishes by cyclic symmetry of $w^{\otimes3}$.

The following small lattice calculation is useful at every other such place. There are $y_+,y_-\in U'$ with $h y_\pm=\zeta^{\pm1} y_\pm$ such that, writing $a=(y_++y_-)/2$ and $b_0=(y_+-y_-)/2$,
$$
     a\equiv w\bmod\lambda U',\qquad
     D_s(a-w)\in\lambda^2\Lambda_s,\qquad
     D_s b_0\in\lambda\Lambda_s\qquad(s=5,10,8,8').                   \tag{33}
$$
Here $D_s$ denotes the coordinate map of §24. For verification work first on $U$ and apply $1-p_9$ at the end. Form $40$-column matrices $E_\pm$ using $e_j+\zeta^{\mp1}h e_j+\zeta^{\mp2}h^2e_j$ on nonfixed orbits, $e_j$ on fixed cosets having the matching scalar, and zero on the other fixed cosets. Stack all four $D_s$ to obtain $D_0$ with $31$ rows. Set $y_\pm=E_\pm z_\pm$ and solve modulo $\lambda^2$ the three systems
$$
   D_0(y_++y_-)=2D_0 w,\qquad
   \lambda D_0 y_+=\lambda D_0 w,\qquad
   \lambda(y_++y_-)=2\lambda w .
$$
In the basis $1,\lambda$ over $\mathbf F_9$ these are $204$ equations in $160$ unknowns with rank and augmented rank both $25$. In this calculation the solution of (30) may be taken as in §28. Lifting the coefficients of $z_\pm$ gives actual eigenvectors as asserted.

Now $a^{\otimes3}-w^{\otimes3}$ projects into $\lambda^2 Q_0$. Expand around the pure $w_s$ in each diagonal component, using (33) and $3\bigoplus_s\Lambda_s^{\otimes3}\subset Q_0$ for the term with no such factor. Thus using $a^{\otimes3}$ changes $c_W$ only by a coboundary in $\bar W$. The tensor $j=a\otimes b_0\otimes b_0$ and its cyclic rotations also project into $\lambda^2Q_0$. Indeed the two $b_0$ factors contribute $\lambda^2$ and either the first factor is pure or its error contributes another $\lambda^2$. Put
$$
        z=\frac{y_+^{\otimes3}+y_-^{\otimes3}}2
                    =a^{\otimes3}+j+rj+r^2 j .
$$
This is invariant under both local generators before twisting. Its boundary after twisting is exactly $\xi\bar z$. Consequently in the smaller lattice the local class $c_W$ is represented up to coboundary by
$$
                 \xi\beta-\partial_W\beta,\qquad
                 \beta=-\bar j-r\bar j-r^2\bar j .
$$
Indeed the difference of the two lifts projects to $\lambda^2Q_0$, so can be corrected into $W$ without changing its boundary. Each summand of $\beta$ is fixed by the simultaneous $h$ on reduction. If $r$ is present, $\xi\beta$ is a coboundary because $1+r+r^2=(r-1)^2$ on reduction, with a cobounding vector $-\xi(r)(r-1)\bar j$ also fixed by the simultaneous $h$. If $r$ is absent this term vanishes. The remaining term is a genuine local torsion boundary. This proves the claimed smaller Selmer condition at all places, including those above three.

Thus the local failure of §28 is specific to isolated three-cycle inertia. The remaining gap in this modified family is global. In particular the ordinary rank conclusion, even on all the stated types, still has to be connected to the Kummer image of this particular Selmer class.
