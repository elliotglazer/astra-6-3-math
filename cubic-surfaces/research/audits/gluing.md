# Common torsor values, gluing and the cohomology of the matching spaces

This is an independent verification of §§3.5–4 of *A candidate termination argument for rational points on smooth cubic surfaces*. The equation numbers refer to the draft of 29 December 2026, SHA-256 `5672e13c59fd780bc06238e4318f7569722b5dd6b033812744301e53720dfa54`. I also checked the use of these constructions at the two boundaries and in the choice of attachment points in §7.2.

**Conclusion.** I find no counterexample to these steps under the inputs below. The same three arithmetic recipes work throughout. The two even numbers of interpolation sites can be fixed before either polynomial degree or the finite cover level. Equation (14) holds for the full spaces with smooth assigned evaluations. It gives no vanishing statement after the further open restrictions. Several tempting weakenings of the argument fail, as the examples below show.

## 1. Inputs and scope

Write $X$ for the smooth cubic surface, $\mathbb T$ for the rank-seven torus and $\mathcal T$ for the actual torsor over $X$. Its total space is smooth geometrically integral of dimension nine. Use the dual frames of the manuscript. A lift $P$ of a starting point belongs to the starting torsor $\mathcal P$. Write $a$ for the number of vector entries in the fixed recipe and $\phi_P$ for (6) on its ordinary domain in $\mathbf A^a$. Smooth vector evaluation means rank nine **in the vector entries**. A target always includes its torsor coordinate.

The following are inputs to this audit.

* Use §2 to obtain the label field $L/K$ of degree three, with labels identified with the roots of $Y^3-d_0$. Equation (3) supplies the point of the original torsor. Its use in constructing the arithmetic vector lift, and identification with a parameter in the starting torsor, also require (1) and §§3.1–3.4. The reductions of the starts avoid the specified finite set outside the prescribed places. The characteristic-zero starts themselves lie in the general open where the frozen indeterminacy has codimension at least two.
* Use §§3.1–3.4 for the homogeneous lifts, the codimension bounds, dominance and the geometric integrality of the generic vector fibre, including the argument with the degree-two cover. The assertion for fixed starts is needed at every admissible geometric start for the uniform reduction argument. A generic-start theorem on its own would leave a gap here. The preceding secant levels must give dominant inputs at those starts, with the specialization identities of §3.4 even if the initial frozen ordinary domain loses a divisor.
* Use the finite-type models of the torsors and evaluation on the ordinary domain after removing finitely many primes. The arithmetic inputs in §2 and the prime choices in the source records RY-01–02 enter below. I include a reduction of the uniform finite-field count to the published hypersurface estimate recorded in HD-04, and the Frobenius argument for the torus version of Lang's theorem. The source and application records for matching and specialization give the background on section schemes and field changes.

The checks here do not prove the inputs in §§1–3.4, purity for the specialized covers in §§5–6, or the later arithmetic implications of the proposed theorem. In particular the extension of the cover over missing divisors is a separate step.

## 2. Smooth evaluation and a common target in the residue field

First consider geometric characteristic zero. For each permissible start, the last secant gives smooth vector preimages even over special targets. Here is a detail about simultaneous generality in §3.4. Fix $\widehat x$ over $x\in X$. On a dense open of the first base point $y$, the third base point $z$ on $xy$ is given by the involution about $x$. This open exists even for special $x$. The projection from a smooth point of the cubic is generically of degree two and separable, and a general direction avoids both the tangent plane and the contained lines. Shrink to the open of distinct transverse intersections. In split local frames the equation in the two input torus variables has the form

$$
                   S^\vee(t_y t_z)=c(y)
$$

for the same isogeny in both slots, with the fixed translation absorbed into $c$. On a dense open with frames, the choices of $u=t_y t_z$ are finite étale over the $y$-open. Each component dominates that open. With $t_y$ arbitrary and $t_z=u/t_y$, each component of this description dominates both input torsors. Thus the two prescribed dense smooth images can be met simultaneously. The involution about one input is locally invertible there and the torus derivative is invertible. Smoothness of the two input recipes supplies the required vector differential. This argument uses existence of dense smooth input images. It needs no claim that the pair variety at this special $x$ is integral.

Now take the product of the parameter of allowed starting lifts and $\mathcal T$ in the fixed model. The map from the rank-nine ordinary vector open to this product, retaining the starting lift, is smooth by the relative Jacobian criterion. The locus $D$ of empty or geometrically nonintegral fibres is constructible. One may apply constructibility of geometric irreducibility of finite-presentation fibres and use smoothness for geometric reducedness. Equivalently, stratify on the base by the generic behaviour of the fibres. In the starting space the condition that a fibre of $D$ have dimension at least nine is constructible by the dimension stratification of its finitely many locally closed pieces. By the fixed-start input, no admissible start over a characteristic-zero field satisfies that condition. A constructible subset of the spectrum of a ring of integers missing its generic point has finite support. This allows the exceptional primes to be fixed **before** the labels.

For clarity, the exceptional targets can be bounded on the base rational grid even over extensions of unbounded degree. On a fixed finite list of affine charts all the defining equations and inequations of the pieces have bounded degrees. On each starting fibre the closures of the locally closed pieces are unions of components of the equation loci surviving the open conditions. Their total geometric degrees are bounded by the iterated hypersurface degree bound. Indeed each time a component is cut by an equation of degree $l$, retain it if the equation vanishes identically and otherwise use the bound $l$ times the old degree from the projective hypersurface section. The latter follows by differencing the Hilbert polynomial of the integral projective closure at arguments $n$ and $n-l$, and discarding multiplicities and components at infinity. If $Z$ is such a closed subset of affine space over $\overline{\mathbf F}_q$, of dimension at most $b$ and sum of component degrees at most $D_0$, then

$$
           \#(Z\cap\mathbf F_q^m)\le D_0 q^b.
$$

For each positive dimensional irreducible component choose a nonconstant coordinate. Slice at its $q$ base-field values. Every slice has smaller dimension and total degree at most the original degree, by proper hyperplane intersection on the projective closure. The zero dimensional case counts geometric points. Induction and summation give the bound. The coordinate can be chosen separately on each component. There is no field-of-definition factor in the estimate.

Consequently the three exceptional sets together cost $O(q^8)$ points. The target has $q^9+O(q^{17/2})$ by Lang–Weil, with uniform complexity from the fixed model. A remaining base-field point has nonempty smooth geometrically integral vector fibres of dimension $a-9$ over the residue fields of the labels. Uniform Lang–Weil gives points on these fibres for all sufficiently large $q$. In dimension zero a smooth geometrically integral fibre is already a rational point. Unit torus translations fit the same argument by including the translating torus as a finite-type parameter. Integral lifts of starts exist locally by the Frobenius argument for tori and smoothness. Over an algebraic closure of the residue field, Frobenius minus the identity on a torus is an isogeny. On the character lattice it is $q$ times a finite-order automorphism minus the identity and hence has nonzero determinant. Translating any geometric point of the torsor by a solution of the resulting Frobenius difference equation makes it rational. First lift the **one target** to the base valuation ring. Lift each required vector to the corresponding label valuation ring over this prescribed target, by smoothness. In particular a totally ramified cubic label field, with just one residue field, causes no obstruction. One solves over its ring and the conjugates are obtained by transport. No assertion about étaleness of a label algebra over the residue ring is needed.

### A smaller finite-field input suffices

The proof only uses a lower bound of order $q^9$ on the target and existence on each selected vector fibre. Here is a way to obtain both from the affine hypersurface estimate alone. It also avoids needing an effective stratification of all geometrically integral fibres.

Take a reduced irreducible horizontal stratum $S$ of the allowed starting space. Over the function field of $S\times\mathcal T$ the ordinary smooth vector fibre is geometrically integral in characteristic zero by the fixed-start input applied at the geometric generic start. If its dimension $m$ is positive, choose a separating transcendence basis of its function field and a primitive element over the rational subfield. Its primitive polynomial after clearing denominators gives a geometrically irreducible affine hypersurface in $m+1$ variables, by regularity of the function field. The rational case allows a linear equation. There are isomorphic nonempty opens of the two models. On the hypersurface side take a principal open. In dimension zero the fibre is a rational point over the generic field, so one simply spreads out that section.

Spread the open isomorphism over a dense open $U$ of $S\times\mathcal T$ by clearing the finitely many defining equations and denominators, including the identities expressing the two inverse maps. Shrink to preserve the total degree $D$ and geometric irreducibility of the hypersurface. For the latter, homogenize and exclude the finite union of projective multiplication images for all nontrivial degree splittings. These images are closed by properness. Preserve also the condition that the polynomial cutting out the deleted boundary is nonzero modulo the equation, by retaining a nonzero minor of the coefficient test for divisibility. The ranks in this test are fixed since multiplication by a nonzero polynomial is injective. Shrink $S$ to the open image of $U$ under the smooth projection. The excluded targets in each remaining starting fibre then have dimension at most eight. Noetherian induction on the remaining starting strata requires only finitely many such descriptions. Vertical strata have image at finitely many arithmetic primes, which are put in the initial exceptional list.

For the spread hypersurface over a field of size $Q$, the lower estimate of K. Slavov, *Nearly sharp Lang–Weil bounds for a hypersurface*, Theorem 1.10, (1.9), as recorded in HD-04, gives for $Q>15D^{13/3}$ at least

$$
          Q^m-(D-1)(D-2)Q^{m-1/2}-(D+0.6)Q^{m-1}
$$

points. For $D=1$ the count is immediate. The removed set costs $O(Q^{m-1})$ by the preceding degree and grid argument. The finitely many choices make the threshold uniform. Apply the same argument to the single geometrically integral target over the arithmetic base, now with $m=9$. The lower bound left after also removing the three exceptional sets is positive for large $q$. Apply the vector-fibre bound over each label residue field of size $Q\ge q$. This alternative needs only the prescribed smooth open of the vector fibre. Other components of a special fibre would not affect this counting argument.

## 3. One global translation and its cost

There is a genuine issue with arbitrary nonunit normalizations. For instance let $E/F$ be an unramified quadratic extension of local fields and $\varpi$ a uniformizer of $F$. The norm on $\operatorname{Res}_{E/F}\mathbf G_m$ and its translate by $\varpi$ are smooth surjections with geometrically integral fibres. Their rational images in $\mathbf G_m(F)$ have opposite valuation parity and are disjoint. Individual dominance and a geometric fibre calculation do not give a common local target.

For the arithmetic lift furnished by (6), take the relative translation **from** that lift **to** an integral choice of starting frame. This fixes the sign of its valuation cocharacter $n_w$. The comparison is constant on the vector variables by the general-start codimension bound and constant units, with descent as in §3.4. A change between integral frames has zero valuation. The cocharacter has finite support by spreading out the fixed arithmetic frame over $L$.

At a place $w$ of $L$ above a place without a label use the compositum of $L$ with the original torus splitting field. It is Galois over $L$ and unramified over $w$, also when $L/K$ itself ramifies. For a prime $W$ above $w$, $n_w$ is fixed by the decomposition group $D_W$ and hence defined over its fixed field $E$. For $\mathfrak q=W\cap E$ one has $E_{\mathfrak q}=L_w$, since the full local Galois group is $D_W$. Choose $\mathfrak q'$ in the same ordinary ideal class away from all prescribed primes, unramified with relative residue degree one over $K$. The class condition has positive density by the ideal class field and Chebotarev. Primes of relative residue degree greater than one have density zero, since their norms are at least the squares of those of the primes below, with bounded multiplicity. This works also for nonnormal $E/K$.

For $(x)=\mathfrak q/\mathfrak q'$ use $N_{E/L}(n_w(x))$. Locally the torus norm is the product of the local norms over all places above the place in question. The only nonunit factor at $w$ comes from $\mathfrak q$ with local degree one and has the prescribed valuation. In particular there is no multiplier $[E:L]$. At the other places of interest all factors are units. The compensating place under $\mathfrak q'$ has a degree-one $L$-factor because $E_{\mathfrak q'}$ is already the base completion. It has a point at infinity on every monic cyclic equation under consideration. Multiplication over the finite support therefore gives one corrected lift, and all three recipes are its conjugates.

Under a later extension, an existing local label persists, and a unit in a valuation ring stays a unit. A place with no label must be over a place with no label. The reduction and norm checks thus apply again over the later fields. The choice of $d_0$ need not make it a unit at those places for this argument about the torsor targets.

## 4. Fixing the two counts before the polynomial degrees

Let $W\subset\mathbf A_L^a$ be the ordinary rank-nine open for the fixed corrected arithmetic start, with map $\phi:W\to\mathcal T_L$. The incidence over $K$ has a precise description

$$
      Z=\mathcal T
          \times_{\operatorname{Res}_{L/K}\mathcal T_L}
                    \operatorname{Res}_{L/K} W ,
$$

where the first map is the diagonal after splitting. Over geometric constants the three vector slots are independent. The projection to $\mathcal T$ is smooth and its geometric generic fibre is a product of three nonempty integral varieties over an algebraically closed field. That product is integral. A smooth total space over a smooth integral base has disjoint open irreducible components, each mapping to an open by smoothness. Each such component would meet the generic fibre. Thus $Z$ is smooth geometrically integral of dimension $3a-18$. This argument uses the fixed starts. At this point there are no polynomial coefficients.

Take a closed point of $Z$ and its finite separable residue algebra, doubling by a direct product if necessary. This gives the positive even degree $r$. Choose an element of this algebra with $r$ distinct geometric coordinates. The forbidden equalities are finitely many proper linear conditions after splitting, so the nonzero discriminant condition can be met over the infinite base field. The evaluation matrix of the powers has nonzero Vandermonde determinant. This gives a primitive element and its separable monic polynomial $g$. If the point is doubled, using the same coordinate on both copies would fail this test. The incidence data can repeat while the coordinates vary.

Separately take a nonempty affine open of $Z$ and a generically finite separable projection to affine space of the same dimension. Noether normalization and restriction away from the branch and nonflat loci give a finite étale projection over a dense open. Let $e$ be its degree, doubled if odd. The order of later choices can be made explicit.

1. Fix $r,e$ as above. Fix the bounds on jets and poles below, then the two polynomial degrees. Only after these choices need one select a cover level, a smooth old coefficient $f$, or the places of its local failures.
2. After the first specialization, the degree of the finite étale projection is unchanged. At every failure of $C_f$ there is no local label by its fibre at infinity. Sections 2 and 3 above supply a smooth local point of $Z$. A proper closed subset of a smooth integral variety has empty interior in the analytic neighbourhood of a smooth local point, by local coordinates and the identity principle. Move each point into the projection open. The local image contains an open neighbourhood by étaleness. Weak approximation on the affine projection base gives a single fibre algebra, of the fixed degree, with a degree-one factor at each failure. The Hilbert choice in §7.2 also permits this. Repeat the algebra when $e$ was doubled. Its factors provide the required common targets and vectors. The algebra need not be a field.
3. The old map must carry endpoint lifts at its three infinity points for these same recipes, with each target in the open of geometrically integral smooth evaluation fibres. The first split interpolation permits this by the free evaluation at infinity. To retain that open at the old specialization, impose it explicitly on the added incidence of infinity lifts. This is an open through the marked split point. The three old values vary dominantly on a general smooth old fibre by the independent evaluation proved in §8 below. Pullback to a dominant marked chart preserves integrality at the generic point by geometric integrality of the evaluation fibres.
4. To realize the attachments use $z^3=f(t)$, with $z=1$ at the chosen infinity in the projective frame. This curve is geometrically integral since a simple root of $f$ precludes a cube. The three old points are labelled by $y=\delta_i z$ for $\delta_i^3=d_0$. The open with $z\ne0$ and geometrically integral smooth evaluation fibres contains the chosen infinity with its lifts. Local frames may be taken on a neighbourhood of infinity and the finite coordinates restricted to that same open. Smooth evaluation makes this incidence smooth, and its geometric generic fibre over the curve is integral. Thus it is geometrically integral with nonconstant $t$. Restriction of scalars from the degree-$e$ algebra gives a product of $e$ copies geometrically, with a rational point above the tuple of infinities. Independently varying the $t$-coordinates makes their elementary symmetric functions dominant onto the monic $h$-space. The distinct finite coordinates off the branch locus form a nonempty open even for duplicated algebras. The pointed specialization of §7.1, when applied to this space, can therefore supply a primitive element and $h$ in the required coefficient open. In the chart of §6.4 project a dense open in $(f,h,A_*)$ first to the $f$-space and then, for the selected $f$, to the $h$-space. These projections contain dense opens, so this use of $h$ does not impose a new value of $e$.

This checks compatibility with the specialization procedure. The existence of the pointed cover and its marked étale chart is an independent requirement of §§5–7.

## 5. Uniform degree budget and freedom of the unassigned values

A convenient overestimate, agreeing with the matching source record, is

$$
               n\ge 2r+6e+p+10,\qquad n'\ge p+10 .
$$

Here $p\ge0$ bounds the pole subtraction at a single ordinary transverse failure in §5.3. To see how it can be chosen before interpolation, take geometric affine frames of the invariant tangent of $\mathcal T$ on a finite cover of $X$ and affine charts of the starts. Write the finitely many entries of the vector differential in these frames as rational functions of the vector entries over the starting function field. A common bound on their denominator degrees works at the generic single hit. The start is general there. At the hit the first nonzero Taylor form of any specialized nonzero denominator has degree at most that bound. The first derivative in the source parameter is free and can avoid the finitely many vanishing conditions on these forms. Use a target frame containing the limiting image. This argument controls the main-component differential at that hit. For a starting divisor the separate reduced-formula argument and the exceptional-scheme matching in §5.3 are required. A bound charging an additional main-component value for *every* point of a starting degeneration would not be justified by this calculation.

The following lengths are per scalar coordinate, on fixed geometric curves.

| Component | Assigned length | Available freedom after the actual assignments |
| --- | ---: | ---: |
| One old split line | $2r$ | $n+1-2r$ |
| Smooth old curve | $3e$ | $3n-3r+3-3e$ |
| One tail line | $3$ | $n'-2$ |

The old smooth curve has genus $3r-2$, from $\pi_*\mathcal O=\mathcal O\oplus\mathcal O(-r)\oplus\mathcal O(-2r)$. One may charge $6e$ on this curve for all double jets, and four on each tail for double jets at both ends. Allow two additional independent double jets and $p+1$ further units of length for the pole and one extra matching value. The indicated bounds leave degree at least $2g-1$ on every smooth normalization component of genus $g$, using degree $3n$ on the smooth old curve. Thus the relevant $H^1$ vanishes, and restriction to each required finite subscheme is surjective. These linear maps remain surjective over the actual nonsplit assignment algebras by faithful scalar extension.

For a start with frozen complement of codimension at least two, a bad evaluation at one unassigned point costs at least two conditions on the free coefficients. Allowing that point to move on a curve costs at most one. Thus a nonempty open of coefficients gives ordinary maps everywhere. The bad incidence is closed on the whole source when the assigned values are ordinary, and properness of the source gives openness on the coefficient side. An additional free value can be required in a smooth dense open. For the first split map this gives the infinity requirement above. Under restriction of scalars the systems over the label fields split into independent linear interpolation problems geometrically. Their dense opens have simultaneous rational choices by density of affine space over the infinite ground field.

## 6. Gluing, the twisting bundle and smooth sections

In a dual frame $b$ of the twisting line $\mathcal B$, the vector becomes $b(v)$. Replacing $b$ by $cb$ multiplies its lifted image by $\beta(c)$. This is an equivariant map of the frame torsor into the pulled-back torsor on $X$, hence an isomorphism after pushout. Inverting that isomorphism gives (9) in the order printed there. In the projective-source convention the nonzero vectors are the dual frames of $\mathcal O(1)$, which fixes the sign.

Over the product of the source and $X$ the corresponding Isom target is a torus torsor, smooth over the source. Trivializing the source frame identifies it locally with a product with $\mathcal T$. Frame changes act by torus translation. Differentiating in the fibre directions and descending gives the invariant tangent bundle and (10), with vertical part $\mathcal O\otimes\operatorname{Lie}\mathbb T$. In particular this bundle on a given source depends only on the underlying map $R$. Differentiating (6) in the vector variables with the base point of the source held fixed gives a global bundle map

$$
                  \mathcal B^{\oplus a}\longrightarrow\mathcal E_R .
$$

The generic rank is nine for the general ordinary interpolation. When an assigned value is already smooth on a component, it witnesses that rank.

At a simple root of $g$, use $x=g$ as local parameter on the base line. The completed local ring of the split source in the product of its three branch rings consists of expressions

$$
         \big(A(x)+\delta_i x B(x)+\delta_i^2 x^2 C(x)\big)_{i=1}^3.
$$

Indeed the evaluation matrix is the Vandermonde matrix times $\operatorname{diag}(1,x,x^2)$. The image contains all triples divisible by $x^2$. Equal constant terms are required, and the vector of first derivatives must lie in the span of $(1,1,1)$ and $(\delta_1,\delta_2,\delta_3)$. This refutes gluing by value alone. For example the three units $(1,1,1+x)$ agree at the origin and their first derivatives fail this test. The imposed zero first derivatives in one common frame suffice. This check works in the local branch rings as well by the same matrix. Use an affine neighbourhood of the common target in the framed target, apply the calculation to its regular coordinates, and use injectivity into the normalization to retain the equations. The resulting maps glue away from the finite singular locus and descend by uniqueness. The common target has to include the frame data in (9).

In (11), near each root of $h$, use $x=h$ as a relative étale coordinate. The blowup charts have $x=uw$ and $xb=u$ respectively. The second chart is flat over the parameter ring by the free basis $1,x,x^2,\ldots,b,b^2,\ldots$ modulo $xb-u$. The first chart is polynomial. The cubic algebra is locally free of rank three over each chart. Dividing out the exceptional factor cubed gives respectively

$$
            y_1^3=d_0(fw^3+uA_*),\qquad
            y_2^3=d_0(f+xb^4 A_*).
$$

At $u=0$ the first chart gives a triple point of the preceding kind, with slopes now the cube roots of $d_0 f(\theta)$. The second is étale over the attachment node at $x=b=0$ because $f(\theta)\ne0$. The three attachments are distinct ordinary nodes geometrically. These checks still work at the split old coefficient if $h$ avoids the zeros of $g$. For any subsequent parameter substitution use the pullback of this flat family.

The exceptional ideal restricts on the main base component to the ideal of the $e$ points and on an exceptional line to $\mathcal O(1)$, as seen from the generators $u,x$ with $x=wu$. Thus (12) restricts to $\mathcal O(n)$ on the old line using $h^{n'}$ and to $\mathcal O(n')$ on a tail. The frame transition at an attachment is a scalar in its endpoint algebra. Rescale the vector by this scalar, with the direction determined by the transition of dual frames. Homogeneity gives precisely the required torus adjustment. Neither a root extraction nor surjectivity of $\beta$ on rational points is involved.

For vanishing on a smooth normalization component, a generically surjective bundle map has a finite-support cokernel. Split off its image. The vanishing for the source after the indicated subtractions passes to the image by $H^2=0$ on a curve, then to the target by the finite-support cokernel. At each triple point the normalization pushforward with twice the point subtracted on every branch embeds into $\mathcal E_R$, by the conductor inclusion in a local frame. The quotient has finite support. This proves $H^1(\mathcal E_R)=0$ on the first split curve. On a triple tail the same proof gives the vanishing even after subtracting all three infinity points, one on each line. Consequently each triple tail supplies arbitrary independent values of $\mathcal E_R$ at its three attachments. In the node union sequence the map on global sections to the sum of attachment fibres is onto from the tails alone. If the old section has $H^1=0$, the entire central section has $H^1=0$. This last step also works for an arbitrary old section in the smooth chart without any old vector representation.

For the passage to parameter spaces use the finite-presentation section chart of the matching source record, MP-02–03. One may work after splitting with seven very ample basis characters, obtained by retaining the primitive hyperplane class and adding large multiples of it to the other basis characters. Sections are then lists of homogeneous coordinates in seven specified source line bundles, with the equations of $X$ in the product and the base-point-free conditions, keeping their actual scalings. The vanishing just proved makes this section chart smooth over the coefficient base. Indeed local lifts across a small extension exist by relative smoothness of the target, and their differences form a cocycle in the tangent bundle tensored with the extension ideal. Its first cohomology vanishes. This verifies the infinitesimal criterion at the chosen points. The fixed torsor identification is essential to specifying this deformation problem.

## 7. The nonproper product calculation and (14)

All cohomology in this section is geometric étale cohomology, and $M$ is a constant finite abelian 3-group. Let $f_i:V_i\to B$ be a finite nonempty collection as in (13) and $f:V\to B$ their fibre product. Work over a strict localization $S$ of the smooth base. It is regular local integral, and each smooth surjection has a section there. The factors and the product over $S$ are regular. Every irreducible component is open and dominates the generic point by smoothness. Geometric integrality of the generic fibres therefore makes each total space integral. The same connectedness gives $f_*M=M$ and the analogous assertion for each factor.

The stalk of $R^1 f_*M$ is $H^1(V_S,M)$, since finite étale torsors and their isomorphisms descend through the filtered system of étale neighbourhoods. Let $j_i$ insert the other chosen sections and let $p_i$ be the projections. For $c\in H^1(V_S,M)$ the class

$$
                      c-\sum_i p_i^*j_i^*c
$$

has zero restriction along every $j_i$, since $H^1(S,M)=0$. It vanishes on the geometric generic fibre by the degree-one Künneth formula. In characteristic zero one can also see that formula by descending the finite data to an algebraically closed subfield embeddable in $\mathbf C$, using geometric invariance and the product formula for topological fundamental groups. For a direct étale calculation use first the field coefficients $\mathbf F_3$ and then induction on the cyclic exponent as in MP-09.

Over the generic field the remaining class comes from that field by the low-degree Galois sequence. It vanishes there by restriction to the simultaneous section. On a normal integral total space a generically trivial finite étale torsor is trivial, since a generic section extends by integral closedness. The displayed difference is therefore zero. Restriction by the $j_i$ also proves injectivity of the sum of pullbacks, again because $H^1(S,M)=0$. The sum of pullbacks is canonical, so these stalkwise isomorphisms give (13).

Two checks on the hypotheses are useful.

* **Special fibres do not compute these stalks in general.** Over an algebraically closed field of characteristic zero take the projection $\mathbf A^2\setminus\{(0,0)\}\to\mathbf A^1$ onto the first coordinate. The special fibre at zero is $\mathbf G_m$, with nonzero first cohomology mod three. Over the strict localization at zero the total space is the affine line over that local base minus one closed point of codimension two. Purity and homotopy invariance give zero first cohomology there.
* **The second cohomology of the base matters.** Take two copies of $\mathbf A^2\setminus\{0\}\to\mathbf P^1$ sending a vector to its span. Each total space has zero first cohomology mod three, with smooth connected fibres. Their fibre product is $(\mathbf A^2\setminus\{0\})\times\mathbf G_m$, with nonzero first cohomology. Here $H^2(\mathbf P^1,\mathbf F_3)\ne0$.

In the actual application the Leray edge sequence is

$$
  0\longrightarrow H^1(B,M)\longrightarrow H^1(V,M)
      \longrightarrow H^0(B,R^1 f_*M)\longrightarrow H^2(B,M).
$$

For $B=\mathcal T^k$ the two outer base groups vanish by (7). To spell out the topology used there, over $\mathbf C$ the rational blowup description makes $X$ simply connected. Its second homotopy identifies with its second homology. The boundary to the torus lattice is the matrix of the Chern numbers of the character lines up to the common sign. It is unimodular for the identity type by the intersection pairing. Thus $\pi_1$ and $\pi_2$ vanish for $\mathcal T$ and its finite products, yielding the needed cohomology by Hurewicz, universal coefficients and comparison. For $\mathcal P$ the matrix is invertible modulo three by (4)–(5), hence its fundamental group has order prime to three. Removal of the inverse image of a finite set of starting points preserves the first cohomology by purity.

For $V_j$ in (8) the common start is allowed to vary. The ordinary smooth locus is obtained by intersecting the $j$ pullbacks of the single-slot locus in a vector bundle. Its complement has codimension at least two by the total-space bound of §3.4 and the smooth projections. Homotopy invariance and purity yield $H^1(V_j,M)=0$. The map retaining the start and all $j$ target values is smooth by the independent full-rank vector differentials. Over the generic start the independent generic target fibres have integral product geometrically. Projection away from the start still gives geometrically integral generic fibre by transitivity of regular field extensions, since the starting parameter is geometrically integral. Surjectivity follows from the fixed-start check of §2 of this audit.

Apply the edge sequence first to each factor in (13). Each factor with zero $H^1$ has $H^0(B,R^1(f_i)_*M)=0$. By (13) and the edge sequence for the product, its $H^1$ vanishes as well. We obtain exactly the following two applications.

1. For $J_{\rm split}$ use $B=\mathcal T^r$ and three copies of $V_r$. The three starts are independent. Each copy uses all $r$ targets.
2. For $J_{\rm vec}$ use $B=\mathcal T^{4e}$. The old component contributes $V_{3e}$. Each of the $3e$ tail lines contributes $V_2$ for one endpoint and the common target of its triple. Enlarge each factor by copies of $\mathcal T$ for all its unused targets. The projections to $B$ are now smooth surjective with geometrically integral generic fibre by base change and reordering. The unused factors preserve $H^1=0$ by degree-one Künneth.

Each product is smooth geometrically integral by the component argument of §4 of this audit. For fixed curves, marked points and frames the linear jet maps split over the geometric field. Adjoining the free coefficients of §5 therefore takes products with affine spaces. The first cohomology calculation persists, proving (14). In particular no divisorial bad-start exclusion, extra moving base-point test or generic target restriction has been imposed in this calculation. Even deleting the origin from $\mathbf A^1$ can introduce a cubic Kummer cover. The passage from the ordinary open back to these full spaces requires the actual unramifiedness argument.

## 8. Components, freedom at the old endpoints and (15)

Use the full vanishing open of the section scheme over the smooth coefficient base. Its components over geometric constants are disjoint open and closed because it is smooth. For an unrestricted monic family of degree $3s$ take one ordinary vector on the base line of degree $m$, with $(s,m)=(r,n)$ or $(r+e,n+n'e)$. Pullback to the cyclic source is fixed by the deck group including the frame identification. For the section on the line, denoted by $\ell$, the three summands of its pulled-back tangent cohomology are those of

$$
             \mathcal E_\ell,\quad
             \mathcal E_\ell(-s),\quad
             \mathcal E_\ell(-2s).
$$

All have zero first cohomology by the vector differential and $m\ge2s$, even for singular monic coefficients. For both moving summands the source of the twisted differential is globally generated and the differential has positive generic rank. Each has a nonzero global section. The two nontrivial characters in the cyclic algebra give nontrivial action on the tangent of the selected smooth component.

The equal-sheet parameter is geometrically rational since the split starting torsor trivializes over a dense open of the rational geometric surface. Its family is defined over the ground field. A geometric choice gives a section over the entire monic coefficient space. The ordinary split parameter is a nonempty open in the geometrically integral parameter used for (14), hence connected. It contains the arithmetic interpolation and meets this equal-sheet family by taking the same start and polynomial on all three lines with the prescribed zero first derivatives. Here the assigned **values vary** in $J_{\rm split}$. Keeping the original numerical values fixed would generally obstruct this meeting. Thus the two pointings select one component. It is Galois stable by the equal-sheet family. Its generic fibre over the geometric coefficient field is integral by localization and has a rational smooth point by the section. The geometric components of an integral generic fibre are transitively permuted. Smoothness makes them disjoint, and the rational point fixes one, so there is just one. Geometric integrality holds on a nonempty coefficient open by spreading out.

Now fix a general smooth old $f$. Use the full single-vector family on this curve, with one variable starting lift. Its ordinary, generically submersive part is integral and meets the equal-sheet family, so lies in the selected chart $\mathscr M_f$. Its evaluation at the three points at infinity, or at all $3e$ attachment points in fixed frames, is dominant. Indeed the freedom in §5 permits independent inputs, the smooth vector evaluations give dominant outputs, and the unused coefficients permit ordinary maps. It would be wrong here to use only polynomials pulled back from the base line. Their values at a split fibre of three points would lie on the diagonal in base frames.

For the larger space $I$, take tail starts in the dense open of starts with frozen complement of codimension at least two containing the arithmetic labels. For any fixed geometric tuple of $3e$ endpoints one can choose such starts first, arbitrary common targets at the $e$ triples, smooth preimages in each slot, and finally ordinary tails. This proves surjectivity after deleting the extra base points. The projection from tail data to the endpoints is smooth because the slot evaluations are smooth, the common target variables vary freely, and the ordinary condition is open. Over general endpoints and general common targets its fibre is geometrically integral by the independent $V_2$ calculation. Forgetting the common targets preserves geometric integrality of the generic fibre by the same regular-extension argument as for $V_j$. The space $I$ is its pullback along old endpoint evaluation. Dominance of that evaluation makes this an extension of the generic endpoint field at the generic point of $\mathscr M_f$. Thus (15) holds and $I$ is geometrically integral. In the application to (14), restrict to this dense open of starts only **after** the full-space calculation. Over an old map coming from one vector with smooth endpoint evaluations, the pullback contains every allowed tail tuple, as required by §6.3.

Finally choose one start throughout and identical vectors on the three tail sheets at each attachment, with an old vector from the base line. This family is geometrically integral. Indeed the start and old vector vary in a nonempty open of an integral space, the tail vectors are obtained by affine interpolation of the prescribed value at infinity and a free value and zero first derivative at zero, and ordinarity and smoothness of the required evaluations are open conditions attainable at a general start. All these prescriptions are invariant under permutation of the attachment points. They give actual sections of (12) on the rational base tree. Its normalization consists of the old line of degree $n$ and the $e$ attached lines of degree $n'$. The positive degrees and independent evaluation from the tails at the nodes give zero first cohomology. Sections therefore extend locally in the full smoothing by cohomology and base change. Ordinarity is open by properness of the source. This identifies the component through that central choice with the component through the final equal-sheet family. Connectedness of $I$ gives the same identification for the other central interpolations. On $u\ne0$ the inverse coordinate formula

$$
                A_*=(F_{\rm new}-fh^3)/u^4
$$

has degree below $3(r+e)$ by monicity, so this is a restriction of the unrestricted final family with independent auxiliary coordinates. The component identification does not depend on a special one-dimensional slice.

## 9. Conditions to retain when applying the argument

The following are necessary safeguards in the proof as checked.

* Use the uniform fixed-start assertion and the *single* corrected arithmetic lift of §3.5. Keep the infinity data inside the good target open for those recipes.
* Duplicate finite algebras only with independent coordinates. Use one common frame at each triple, with the stated jet conditions. The data at ordinary nodes require only equality in the identified endpoint frame.
* Vary the starting lifts and all target values in the calculation of (14). Keep the divisors of the matching space until the separate extension test. Use all sections on the smooth old curve for endpoint dominance.
* The degree bound for the later boundary tests relies on the reduced frozen formula and on the exceptional components supplying their own matching values, as explained in §5.3 of the manuscript. The finite-cover argument additionally needs the extension and injection in §§5–6. Neither follows from (14).

These are the limits of the verification here. No condition on the specialized cover has been inferred from the arithmetic existence of an ordinary map alone.
