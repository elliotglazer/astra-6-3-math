# Independent audit of the nine-node reduction by units

**Verdict.** The reduction over $\mathbf Q$ works. The linear relation of the six grid factors rules out a genuine obstruction to an equivariant integral matrix of valuations. One can clear the remaining ideals in the fields of the individual slots. No global norm condition on these generators remains. The auxiliary projective cubics are defined over $\mathbf Q$, and when the grid action is transitive every rational point on each such cubic gives an actual point of the input threefold.

This argument gives an alternative to searching the Brauer group of the blowup in lines 168–175 of **decision.tex**. It does not change the manuscript or imply the Hasse principle for the nine-node input. The auxiliary list must be tested separately for a single member soluble at every place.

## NU-01. Inputs and geometric coordinates

We use the following source records. Hashes identify the versions checked on 29 December 2026.

| Record | SHA-256 | Input |
| --- | --- | --- |
| [nine.md](../../verification/sources/nine.md) | `BC69856C20C7FB3F8EDDA85C9E3A71E30C6D72A9BA1B858B2DC0CC38D915779D` | NI-02, NI-04 and the permutation-plane geometry of NI-07 |
| [effective.md](../../verification/sources/effective.md) | `E43AA5019009952718FC01F731C153DE3DE8445700BFD17FAD4D035A8A67C8F5` | EF-03 through EF-07, applied to the splitting field of these six hyperplanes |
| [singular.md](../../verification/sources/singular.md) | `18F4BE2D36D8ED7FC57F0EB5EC553A1ED347C5072DDF73C98EF552376C1718CB` | SN-01, SN-02 and SN-04 through SN-05 |
| **decision.tex** | `C80F60DC34C5E4B9433E5167AD125DC0EDCBF45EDC8BE301265C80768DDC3A1D` | Input branch at lines 156–175 |

Let X be a geometrically integral cubic in $\mathbf P^4_{\mathbf Q}$ whose geometric singular locus consists of exactly nine distinct points. By NI-02 these are ordinary nodes and the nine planes form the grid. The six hyperplanes spanned by rows and columns are intrinsic up to permuting and interchanging the two triples. Normalize each of their linear forms by its value on the same rational vector off all of them. The normalized forms are genuinely permuted by Galois. In particular there are no multiplicative Galois factors on individual coordinates. Choose a finite Galois field $L/\mathbf Q$ of definition, and write $G=\operatorname{Gal}(L/\mathbf Q)$.

The five-space of the input embeds by these six coordinates into a permutation vector space of dimension six. Its equation there is one invariant linear relation $\ell=0$, with every coefficient nonzero. Indeed the relation space has dimension one and is the annihilator of a rational five-space. The expanded cubic is the restriction of $a\prod x_i+b\prod y_j$, with nonzero coefficients permuted with the triples since the two products restrict to linearly independent polynomials. The geometric locus in the open torus is given by
$$
         \ell(x,y)=0,\qquad
         \chi(x,y):=\frac{\prod_{i=1}^3 x_i}{\prod_{j=1}^3 y_j}
                   =\rho,\qquad \rho=-b/a .
$$
The elements fixing the two triples separately fix $\rho$, and an exchange sends it to $\rho^{-1}$. One need not make $\rho=1$.

The rational vectors of any of the permutation spaces used below are the tuples over L satisfying $p_{g i}=g(p_i)$. For one orbit the coordinates are the conjugates of one entry in the fixed field of the stabilizer. The embedding maps identify this field tensored with L with the product of copies of L, by separability. This gives a rational basis even for the twisted permutation data. A rational projective point always admits a rational vector representative in this basis. Simultaneous rescaling by a rational scalar does not affect either equation above.

The action on the index pairs $(i,j)$ is the action on the nodes by NI-02. A nontransitive action has an orbit of size one, two or three, since its image has order dividing 72 and a decomposition $9=4+5$ is impossible. The first two cases give a point or the line through a conjugate pair on X. With a three-element orbit the conjugate-triple theorem of NU-05 applies to X. We may therefore assume transitivity on pairs. The subgroup preserving the two triples separately is normal of index at most two. Its orbits on the nine pairs have equal size, and there can be at most two of them. Nine is odd, so this subgroup is still transitive on pairs and hence on each triple. At a rational point a zero entry forces all entries of its triple to be zero, and the product equation then forces a zero in the opposite triple. This would make the whole vector zero. Thus every rational projective point in the case under study is in the displayed torus open.

All these data are effective. For example, one may compute the finite plane and node sets in affine charts by polynomial arithmetic, or enumerate finite number fields and explicit planes until the nine distinct planes of NI-02 have been found. The two procedures need only the proved count and rank tests on linear spans. One can normalize, form a splitting field, determine the finite permutation action and solve for the relation and the two coefficients by linear algebra.

## NU-02. The local obstruction and a uniform lift

Take S containing the real place, primes ramified in L, all primes under the supports of $\rho$ and the coefficients of $\ell$, and the bound of EF-05 for the intermediate fields of L. This finite set is fixed before the putative rational point is chosen.

Suppose for the necessity argument that $p=(x,y)$ is a rational representative of an actual point. At a finite place $w\mid p_0$ of L over $p_0\notin S$, use additive valuations with a local uniformizer of value one. Put
$$
  \alpha_i=v_w(x_i),\quad\beta_j=v_w(y_j),\quad
  c_{p_0}=-\min\{\alpha_i,\beta_j:1\le i,j\le3\},\qquad
  a_i=\alpha_i+c_{p_0},\quad b_j=\beta_j+c_{p_0}.
$$
The equality of the two sums follows from $v_w(\rho)=0$. The global minimum across the six entries is independent of the prime over $p_0$ by equivariance. Adding $c_{p_0}$ is realized by rational scaling by $p_0^{c_{p_0}}$, since there is no ramification. The adjusted entries are nonnegative, their sums agree and at least two entries vanish. The last property follows from $\ell(p)=0$ because all six coefficients are units at w. With a unique least valuation the corresponding term could not cancel.

**Why the last condition matters.** Suppose a decomposition action cycles the three rows and fixes each column. An invariant integral matrix must have column sums divisible by three. Equal sums alone permit the margins $(1,1,1)$ and $(0,1,2)$, for which no common integer shift can make all three column sums divisible by three. This would be a real counterexample to a clearing rule based on the norm ratio alone. It is excluded by the unique minimum. A second hazard is to require nonnegative matrix entries. For example let a symmetry interchange rows one and two fixing all columns, with margins $(1,1,0)$ and $(1,1,0)$. A nonnegative matrix would use only the two identical rows, so could not have columns of sum one. Fractional ideals allow negative entries.

**Check of the decomposition-group rule.** The case split with fixed rows and columns is also valid. For a triple-preserving subgroup a nontransitive action on a triple fixes a letter. If it fixes a row $i_0$ and a column $j_0$, use the unshifted margins, place the off-centre row sums in column $j_0$ and the off-centre column sums in row $i_0$. The crossing is $\alpha_{i_0}+\beta_{j_0}-\sum_i\alpha_i$. With transitivity on both triples all entries are equal and a common shift suffices. If only the row action is transitive, put $\alpha_i=r$. Unless all entries coincide, the least column value is strictly below the average r and repeated by the linear relation. The three column values therefore agree modulo three, since their sum is $3r$. After subtracting the minimum, each column can be spread equally over the rows. The other case follows by transpose. When the decomposition group contains an exchange g, the subgroup preserving the triples is normal and the two actions of this subgroup are conjugate. If the subgroup fixes $i_0$, the pair $(i_0,g i_0)$ is invariant as a slot since $g^2$ fixes $i_0$. The preceding crossing formula respects this exchange. Make each choice at one w and transport to the other places above the same rational prime. This guarantees one common shift.

Here is a shorter equivariant formula avoiding any classification of the decomposition group. We require an integer matrix $m(w)$ whose two margins are $a,b$. Write $d=\sum a_i=\sum b_j$.

* For $d=0$ use the zero matrix.
* If exactly one $a_i$ is positive, put the entire vector b in that row, with zeros elsewhere. If exactly one $b_j$ is positive, use the transposed rule. When both rules apply they coincide.
* Otherwise both supports have size at least two, and at least two of the six entries vanish. The supports therefore both have size exactly two. Let $i_0,j_0$ be the unique zero row and column indices. Set
$$
     m_{i j_0}=a_i\ (i\ne i_0),\qquad
     m_{i_0 j}=b_j\ (j\ne j_0),\qquad
     m_{i_0 j_0}=-d ,
$$
  and all four remaining entries zero. The exceptional row and column sums are each $d-d=0$.

The formula commutes with arbitrary row and column permutations and with exchanging the triples and transposing the matrix. In particular it is invariant under the decomposition group at w and $m_{g s}(g w)=m_s(w)$ for a slot s. The all-zero input contributes zero, so only finitely many matrices are nonzero. No assertion of uniqueness or globally compatible choice of local uniformizers is needed.

## NU-03. Clearing all good primes simultaneously

For each orbit choose a slot s and put $K_s=L^{G_s}$ for its stabilizer. For every prime $\mathfrak q$ of $K_s$ outside S assign exponent $m_s(w)$ using any $w\mid\mathfrak q$. The exponent is independent of w because $L/K_s$ is Galois with group $G_s$ transitive on these primes. Passing from $\mathfrak q$ to w preserves the normalized valuation, since $p_0$ is unramified in L. These exponents form a fractional ideal of the localized ring of $K_s$. They need not give a principal ideal in the original ring of integers.

By EF-05 the localized class group is zero. In brief, if an integral basis of a degree-d field has conjugates bounded by B, an ideal of index m contains a nonzero difference of two sums of the basis with coefficients between zero and $\lfloor m^{1/d}\rfloor$. Its norm is at most $(dB)^d m$. Multiplying its principal ideal by the inverse of the original ideal gives a representative of the inverse class of index at most $(dB)^d$. Taking S to contain the rational primes through this bound for each intermediate field kills all classes. This is why merely principalizing ideals in L is insufficient and unnecessary.

Choose a generator $z_s$ in $K_s^\times$ and put $z_{g s}=g z_s$ on each orbit. This is well defined and has exactly the required good valuations at every prime over $p_0$ by the transport formula. Let
$$
   \pi(z)=\left((\prod_j z_{ij})_i,(\prod_i z_{ij})_j\right),\qquad
   p'=\left(\prod_{p_0\notin S}p_0^{c_{p_0}}\right)p\,/\,\pi(z)
$$
with entrywise division and the product over rational finite primes. The exponent at w of each row coordinate of $p'$ is $\alpha_i+c_{p_0}-a_i=0$, and similarly for each column. Thus $p'$ is a rational equivariant tuple of S-units with $\chi(p')=\rho$. There is no requirement that $\ell(p')=0$. The linear equation is retained as $\ell(p'\pi(z))=0$, with the same z at all places. This construction is only an existence argument starting from p. No search for the unknown good primes supporting p occurs in the decision procedure.

## NU-04. The finite list with the twist retained

Let $B$ be the group of equivariant six-tuples of S-units of L. It is the product of the unit groups of the localized fields of one representative per six-index orbit. Let $B_0=\ker(\chi|_B)$, where $\chi$ is computed in the S-units of L with a fixed ordering of the two triples. The map on B is a homomorphism even when Galois can interchange the triples. Its image then lies in the subgroup on which the exchange inverts values. We ask for the prescribed element $\rho$ in the whole unit group, thereby retaining the exact equality in L.

EF-06 provides finite presentations, including torsion, for all these groups of units. Conjugating each generator, multiplying, and enumerating words in the target generators gives its image with certified equality in L. Integer row and column operations on the exponent lattices, including the relation lattices, decide membership of $\rho$ and produce a preimage if one exists, along with generators for $B_0$. More explicitly solve a matrix equation in which the columns are the images of the source generators and the negatives of the target relations. The homogeneous solution lattice projected onto the source exponents maps onto $B_0$. These operations use integer division with remainder to reduce pivots, retaining the integer transformations. No logarithmic equality test is needed here.

If there is no preimage, no rational point of X exists in this transitive case. Otherwise, with one preimage $s_0$ and generators $h_1,\ldots,h_d$ of $B_0$, use the list
$$
                    s=s_0\prod_\nu h_\nu^{e_\nu},
                    \qquad 0\le e_\nu<3 .
$$
Repetitions are harmless. For $h=(u_i,v_j)\in B_0$ put $A=\prod u_i=\prod v_j$. This is rational even with interchanges. The slot tuple $t_{ij}=u_i v_j$ is equivariant and satisfies $\pi(t)=A h^3$. Hence if $p'=s h^3$ then $p$ is projectively $s\pi(tz)$, and $tz$ is one rational slot tuple with no zero entry. In particular the equality in the kernel of $\chi$ was used before cubing.

**A second check independent of solving the constrained unit equation.** In each six-coordinate orbit reduce independently modulo cubes of the S-units of its stabilizer field, transporting entries equivariantly within the orbit. Write the resulting decomposition as
$$
        p'=(r_i u_i^3,s_j v_j^3), \quad A=\prod u_i,\quad B'=\prod v_j .
$$
Here the combined triples of r and s form an equivariant tuple, as do the combined triples of u and v. Dividing by $\pi((u_i v_j)_{ij})$ gives the projective point
$$
             [\,\xi r_i:s_j\,],\qquad
             \xi=A/B',\qquad
             \xi^3=\rho\,\frac{\prod s_j}{\prod r_i}.
$$
For each finite choice of the residues one can factor this cubic over L, enumerate the roots in L and retain the projectively Galois-fixed points by direct testing. The true output is among them. Any retained point can be turned into a rational vector by dividing by a rational linear functional on the permutation space nonzero at that point, as one sees by applying Galois to both numerator and denominator. It still satisfies the ratio equation. The vector need not have unit coordinates at all good places for use in the next step. In particular, working with arbitrary cube representatives and simply discarding the scalar $\xi$ would lose a possible root of unity or violate the twisted ratio. Both finite-list methods avoid that error.

## NU-05. The projective cubic and the exact published implication

For a representative s from either list define $Z_s$ on the projective eight-space of the nine slot permutation coordinates by
$$
                   \ell\big(s\pi(z)\big)=
                   \sum_{i=1}^3 c_i\prod_{j=1}^3 z_{ij}
                   +\sum_{j=1}^3 d_j\prod_{i=1}^3 z_{ij}=0 .
$$
Here the coefficients are the corresponding entries of $\ell$ times those of the chosen rational vector s. They are all nonzero. The six monomials are distinct, and row and column products commute with permutations and transpose. Hence the polynomial is cubic and defined over $\mathbf Q$ in a rational basis of the nine-space, even if the coefficients in the six-term display live in L.

Any rational projective point of $Z_s$ has a rational vector representative and thus all slots nonzero by transitivity on the nine slots. This is the crucial reason that the projective boundary produces no false positive. The vector $s\pi(z)$ has ratio $\rho$ because the products of the two triples of $\pi(z)$ coincide. It satisfies $\ell=0$ and descends to X. Conversely NU-03 and NU-04 give a rational point of some $Z_s$ whenever X has a rational point. This converse uses rationality over $\mathbf Q$ of the **whole** slot tuple. It would not follow from separate choices of monomial roots over completions.

The arithmetic input is J.-L. Colliot-Thélène and P. Salberger, [*Arithmetic on some singular cubic hypersurfaces*](https://doi.org/10.1112/plms/s3-58.3.519), *Proc. London Math. Soc.* (3) **58** (1989), 519–549, [Theorem, p. 519, published scan](https://www.imo.universite-paris-saclay.fr/~jean-louis.colliot-thelene/CTSalberger.pdf#page=1). The source and correction checks are recorded in [NI-04](../../verification/sources/nine.md#ni-04) and [SN-05](../../verification/sources/singular.md#sn-05). The existence implication requires a cubic in projective dimension at least three over a number field, a conjugate triple of distinct singular points and points over all completions of that field. It does not require isolated singularities, exactly three singularities, smooth local witnesses or geometric integrality for this implication. The dimension-four proviso concerns weak approximation.

One can verify stronger geometric properties directly. Over an algebraic closure the polynomial has degree one in each individual variable. In any factorization its variables therefore split between the factors. A variable from each of two different nonconstant factors would occur together in some monomial of the product, by the disjointness of the variable sets. Variables in different rows and different columns never occur together. This forces every such pair to belong to the same factor, and any two slots in the same row or column share a third slot in neither of their rows or columns. All nine variables would belong to one factor. This proves geometric integrality. The partial derivatives are linearly independent, since each of their quadratic monomials occurs in exactly one derivative. In particular this cubic is not a cone.

For each of the six permutations $\tau$ of three letters take the vector with ones in positions $(i,\tau(i))$ and zeros elsewhere. Every row and column has just one nonzero entry. Thus the polynomial and all its first partial derivatives vanish at this projective point. This is a check of singularities **of the descended cubic**, since the change from the permutation basis to a rational basis is invertible after extension. The group permutes the six vectors by left and right multiplication of the permutations and possibly inversion. Their two parity triples are preserved up to interchange, with no coefficient-dependent rescaling of the z-coordinates. Let K be the fixed field of the kernel of the parity-interchange action. Then $[K:\mathbf Q]\le2$. Over K a fixed point in either triple gives a K-point immediately. Otherwise the three elements of either triple form a transitive orbit. These are the required three conjugate singular points. They even have disjoint supports within the triple.

If $Z_s$ has points over every completion of $\mathbf Q$, base change gives a point over every completion of K for this same s. The theorem for $\mathbf P^8_K$ now supplies a K-point unless one was already found. If it is not rational over $\mathbf Q$, its line with its conjugate descends to $\mathbf Q$. This follows, for instance, by spanning over $\mathbf Q$ with the trace and a scaled difference of conjugate representatives. The line either lies in $Z_s$ or cuts an effective cubic divisor containing the two conjugate points. Subtracting them leaves a rational point of degree one. Thus a $\mathbf Q$-point is obtained. The intermediate K-point need not have full support. The final $\mathbf Q$-point does by the transitive argument above.

## NU-06. Decision and limits of the conclusion

The proved equivalence in the transitive branch is
$$
 X(\mathbf Q)\ne\varnothing
     \quad\Longleftrightarrow\quad
 \exists\,s\ \text{in the finite list such that}\ 
                    Z_s(\mathbf Q_v)\ne\varnothing\ \text{for all }v.
$$
The quantifiers cannot be reversed. To decide, enumerate rational points of X and in parallel search for one obstructing place for each list member. The list is effective and finite even though the ideals used in proving the necessity direction depend on the unknown rational point. For each integer-cleared homogeneous auxiliary form enumerate primes and positive exponents, looking for absence of a primitive zero modulo the corresponding prime power. Absence certifies local insolubility. Conversely if there is no $p$-adic point, compactness of the primitive vectors in $\mathbf Z_p^9$ forces such a missing level. At infinity the odd cubic on a connected sphere has a zero. Hence on an insoluble instance every member eventually receives a negative witness. On a soluble instance the rational search terminates. For the initial nontransitive branch use NU-01 and the same local test on X if a conjugate triple is the small orbit.

The procedure uses neither the comparison of Brauer groups in **grid.tex** nor the inaccessible chapter text discussed in NI-01. For the original affine problem one still needs the separate argument [SN-02](../../verification/sources/singular.md#sn-02) for avoiding the omitted hyperplane on the geometrically integral nonconical input. No smoothness or unirationality assertion about the auxiliary cubic is needed for that step. The construction does not settle any of the separate hypotheses for smooth cubic surfaces.
