> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Geometric first congruence for the cyclic base change of the surface pencil

Working note, 28 December 2026. All topology is over $\mathbf C$, with $\mathbf Z_3$ or $\mathbf F_3$ coefficients. We use the comparison isomorphism for finite coefficients to read the resulting finite-level monodromy geometrically. This note addresses polarization, integral monodromy and a lattice calculation for the arithmetic proposal. It does not assume a rational point on the fixed cubic.

## 1. Statement and inputs

Fix a smooth cubic surface $X=(F=0)\subset\mathbf P^3$. Vary an affine cubic $G$ and write the threefold in $\mathbf P^3\times\mathbf P^1$ on one chart as
$$
                              F s^3=G .
$$
We consider either of the following linear systems.

* Vary $G$ through smooth cubics.
* Fix a general point $p$ outside $X$ and vary $G$ with one ordinary double point at $p$. Resolve the persistent singularity of the threefold by the blowup of $(p,0)$.

In both versions one can impose $G|_{T_0}=0$ on the reduced triple $T_0=X\cap\ell$ of a general fixed axis. We take $C=X\cap(G=0)$ smooth. Write $W$ for the resulting smooth threefold, $\tau:s\mapsto\zeta s$ and $\lambda=\tau-\tau^{-1}$. Let $Y=\operatorname{Bl}_C\mathbf P^3$. The map $\pi:W\to Y$ forgets the cube root. On homology put
$$
       B=H_3(W),\quad P=\pi^*H_3(Y),\quad
       T=\ker(\pi_*:B\to H_3(Y)),\quad
       Q=B/P .
$$

The star on homology is by duality. We identify $Q$ with the orthogonal projection of $B$ onto $T_{\mathbf Q_3}$. Let $L$ be a Lagrangian in $H_3(Y)/3\simeq H_1(C)/3$ and $T'$ its inverse image in $Q$ under $Q\to Q/T\simeq H_3(Y)/3$. This is the lattice of a principally polarized isogenous middle factor. A suitable $L$ is defined over an extension of degree prime to three. Write $M=T'/\lambda T'$.

**Claim, with the residual Picard input below.** On the geometric subgroup stabilizing $L$, the first digits
$$
          (\delta-1)/\lambda\bmod\lambda,\qquad
          \delta|_M=1,
$$
contain **every** self-adjoint endomorphism of $M$ for its residual symmetric form. This holds in dimensions $32$ and $31$, respectively. There is no need for a characteristic-zero big-monodromy theorem. In particular the algebra generated is full and the geometric representation on the rational Eisenstein space is absolutely irreducible. A mark or a larger residual field used in the arithmetic application must be checked against the specific elements used in §7. Triviality on $M$ need not mean triviality on $H_1(C)/3$.

The residual Picard input concerns
$$
                      N=T/\lambda Q .
$$
Its symmetric form is nondegenerate. Use the identification
$$
 N \simeq
 \{(a,b)\in(\operatorname{Pic}X\oplus R_G)/3:
                  H_X a=H_G b\}\big/\langle(H_X,H_G)\rangle,       \tag{1}
$$
with $R_G=\operatorname{Pic}G$ for a smooth second surface, and the orthogonal complement of the exceptional root on the minimal resolution for a nodal surface. Here $H$ denotes the hyperplane class. We need only the following consequences of (1).

1. The group action is the natural one. The root lines in $N$ at ordinary new nodes of $G$ are the reflection lines of the corresponding surface roots in
$$
                    J=\{(0,b): H_G b=0\}\subset N .
$$
2. The form is up to a common unit $a\cdot a'-b\cdot b'$. In particular $J$ is degenerate since its nonzero vector $(0,H_G)$ is orthogonal to it.
3. In the nodal family the extra vanishing cycles at a degeneration of the quadratic part at $p$ map to $J$. This is the support property that cycles localized away from $X$ give zero first component.

The chain computation of the author of [decision_without_points](decision_without_points.md) supplies these inputs, using the opposite sign for the second Picard coordinate. Sections below separate the topological and congruence arguments from that calculation. For sign conventions one can use either $\tau-1$ or $\lambda$ in forming the lattice quotient. They are associates on $T$.


## 2. Integral lattice and principal polarization

Here are details of the lattice facts. In the smooth case weak Lefschetz for the ample equation of bidegree $(3,3)$ gives $H_1(W)=0$, $H_2(W)=\mathbf Z_3^2$ and no torsion in $B$. Adjunction gives $h^{3,0}=0$. The genus of $C$ is $10$, so $\chi(Y)=4+2-20=-14$. Branching at the two disjoint distinguished fibres of $Y$ gives
$$
 \chi(W)=3(-14)-2(9+9)=-78,\qquad b_3(W)=84.
$$
The rank of $P$ is $20$. The $\tau$-invariants over $\mathbf Q_3$ are precisely the pullbacks by the finite quotient.

The projection $\pi_*:B\to H_3(Y)$ is surjective integrally. One direct check is to vary $G$ by adding $bF$ with $b\in\mathbf A^1$. For a general pair the cubic pencil is Lefschetz and the total threefold family over this affine parameter is smooth. Its finite-$s$ part is $(Y\setminus X)\times\mathbf A^1_s$ by $b=s^3-G/F$, using the regular pencil coordinate on $Y\setminus X$. It surjects on $H_3(Y)$ by the Gysin sequence and $H_1(X)=0$. On the other hand $H_3$ of a regular member surjects onto $H_3$ of this family. Indeed over a disc containing the critical values, the only handles are the middle thimbles of real dimension four. One can morsify the isolated $A_2$ singularities in small balls, or use the cone pairs for their Milnor fibres. The part outside the disc adds no further homology by proper smoothness. Generality of the fixed pencil suffices here since the integral property persists under smooth deformation. This calculation only asserts surjection. The thimbles of this one pencil need not span the full integral primitive lattice.

In the nodal case the local equation is the threefold $A_2$ singularity
$x_1^2+x_2^2+x_3^2=s^3$. Its Milnor fibre has two middle generators with intersection a unit. To see the latter, project a smoothing to the $s$-disc and use matching spheres over two successive edges between the three roots. The vanishing real two-spheres in the quadratic fibres shrink at the ends. In a chart at the common endpoint the two real three-planes have distinct phase modulo $\pi$, so there is a single transverse intersection. The rank is two by the Jacobian algebra and the Milnor bouquet theorem. Thus this pair is a basis by unimodularity of its own pairing. The link is a homology sphere by the sequence of the Milnor fibre and its boundary. The blowup is smooth and its exceptional quadric cone contributes one class in degree two and no middle homology, as one sees from its cell decomposition. Excision gives $b_2=3$, $b_3=82$, and removes exactly the unimodular vanishing pair from $B$. These two cycles project to zero in $Y$ by local support, hence surjectivity to $H_3(Y)$ persists. The pair is primitive for the deck action, which cyclically permutes the three oriented edge spheres and has no nonzero invariant there. In particular $\pi^*\pi_*=1+\tau+\tau^2$ holds on middle homology also after this surgery. The exceptional divisor pairs with a ruling line by $-1$ and supplies an integral extra generator for degree-two cohomology. The Hodge type of $B$ remains of level one, for instance by adjunction on the blowup, since a three-form would also give one on the singular hypersurface by extension of sections of its invertible dualizing sheaf.

Let $e$ denote the unimodular symplectic intersection pairing. The two maps are adjoint and $\pi_*\pi^*=3$. Thus $P$ is primitive and $T=P^\perp$ is primitive. Orthogonal projection identifies
$$
 Q=T^\#=\{v\in T_{\mathbf Q_3}:e(v,T)\subseteq\mathbf Z_3\},
 \qquad Q/T\simeq H_3(Y)/3=:D .
$$
Indeed $B\to T^*$ is onto by primitivity. For projections $v,w$ of $a,b\in B$ one has
$$
       e(v,w)=e(a,b)-\tfrac13 e_Y(\pi_*a,\pi_*b).                \tag{2}
$$
In particular the discriminant pairing is the negative of the form on $D$ in the indicated coordinates. The quotient $Q/T$ has trivial deck action. The ring $\mathcal O=\mathbf Z_3[\tau]$ is the Eisenstein DVR on $T$ and $\lambda^2=-3$. Thus $\lambda Q\subseteq T$, and $T,Q$ are free of rank $n=32$ or $31$ over $\mathcal O$. The intermediate $T'$ of §1 is self-dual by (2).

The intermediate Jacobian is principally polarized. The complementary factor with lattice $T$ has polarization kernel $D$ and it is killed by $\lambda$. The same conclusions hold integrally away from three by the trace splitting. A maximal isotropic subgroup $L$ gives a principally polarized quotient with lattice $T'$. One may obtain this quotient over a field of degree prime to three. The number of Lagrangians of the symplectic space $D$ is $\prod_{j=1}^{10}(3^j+1)$, by counting incident pairs with a line and inducting on symplectic reduction at the line. Hence at least one Galois orbit has size prime to three. This argument allows specialization first and choice of a Lagrangian afterwards. If a nontrivial cyclotomic sign is required one may need to ensure the chosen field omits $\mu_3$. A sufficient condition is that the image on the Lagrangians of the positive subgroup is already transitive, as is the case after keeping the geometric symplectic image below by Hilbert irreducibility.

On $M$ use the nondegenerate symmetric form
$$
                \beta(v,w)=e(v,\lambda w)\pmod3 .
$$
It is nondegenerate since $T'$ is self-dual and $\lambda^\dagger=-\lambda$. Put $S=Q/\lambda Q$ and $U=\lambda Q/\lambda T'$. We use the two sequences
$$
 0\to N\to S\to D\to0,\qquad
 0\to U\to M\to S_L\to0,
 \qquad S_L=\operatorname{preim}_S L.
$$
Here $U\simeq D/L$ is totally isotropic, $U^\perp/U=N$ and the perfect pairing of $M/U^\perp=L$ with $U$ is induced by $e_Y$ by (2). In particular $\dim N=n-20$. The natural pairing $T\times Q\to\mathbf F_3$ given by $e(r,\lambda w)$ descends in the second entry to $S$. We use it with actual $r\in T$ and write $\beta_r(w)$.


## 3. The divisorial degenerations

We work with the affine space $\mathcal V$ of allowed $G$ and may remove from it any closed set of codimension at least two when computing divisorial monodromy. The only divisorial degenerations are as follows.

* An ordinary node of $C$ away from the fixed points, with both surfaces smooth at this point. The threefold has three ordinary nodes permuted by the deck transformation. In local coordinates $F=x$, $G=a x+q(y,z)+\cdots$ with $a\ne0$ and $q$ nondegenerate. The three nodes occur over $s^3=a$, and the transverse displacement of the constant term smooths each simply.
* An ordinary new node of $G$ away from $X$ and the fixed point $p$, if present. The threefold has one $A_2$ point with the simple smoothing of §2. The deck action on the smoothing permutes the matching spheres. The monodromy on the vanishing pair is $-\tau$ or $-\tau^2$, since in the weighted homogeneous smoothing one turns the quadratic variables by $-1$ and the cubic coordinate by a cube root of unity. The antipodal action on each two-sphere has degree $-1$.
* In the fixed-node system the quadratic form at $p$ drops to rank two. Write $G=x_0q_2(x)+c_3(x)$ with $p=(1:0:0:0)$ and $x=(x_1,x_2,x_3)$. In the blowup at $(p,0)$ the exceptional equation is $q_2(r)=0$ in coordinates $[r:s]$. The coefficient of the exceptional parameter is $c_3(r)-s^3 F(p)$. For a general rank-two degeneration the cubic is nonzero at the nonzero radical direction. There are precisely three singularities of the strict transform, over the radical with this coefficient zero. They are ordinary nodes by the two nonsingular quadratic directions together with the product of the exceptional parameter and the transverse $s$ direction. They are smoothed simply by varying the value of $q_2$ on its radical. The three nodes are permuted by $\tau$ and their vanishing cycles have zero pushforward to $Y$ by support near $p$.

Here are details justifying the required generality. It suffices to work with the prescribed axis, since the unconstrained systems contain it. For the smooth-surface system the cubics contain all products of a linear form through $\ell$ with a quadratic, and on $\ell$ their restrictions are multiples of $F|_\ell$. Off $\ell$ they supply all second jets. On $\ell$ away from $T_0$ singularity of $G$ requires vanishing of that multiple and two additional normal derivatives. At each point of $T_0$ the three first derivatives of $G$ are arbitrary, and its first derivatives restricted to $X$ have rank two. These exceptional sets give no discriminant divisors.

For the fixed-node system arrange $\ell=(x_0=x_3=0)$. The quadratic $q_2$ is arbitrary. The cubic $c_3$ restricts on $(x_3=0)\subset\mathbf P^2$ to a multiple of the given binary cubic. Where $x_3\ne0$, ratios from the subsystem $x_3$ times a quadric in $x$ recover the projection to the plane, and $x_0q_2$ then recovers the remaining coordinate. This gives an embedding on that open. A general new node of $G$ there comes from ordinary tangency of $q_2=0$ and $c_3=0$ in the plane. Indeed the critical equations are $q_2=c_3=0$ and $dc_3=-x_0dq_2$ in the two plane directions. At an ordinary contact the $x_0$ variable pairs with the transverse derivative of $q_2$, leaving the nonzero second derivative along the conic.

Over $x_3=0$ away from the three prescribed projected points a singularity of $G$ requires the binary multiple to vanish. For a general member under that one condition, $q_2$ cuts the line transversely and the residual conic of $c_3$ avoids those two points. There is no singularity there. At a prescribed projected point a singularity outside $p$ requires $q_2=0$ there and dependent plane derivatives, two independent conditions generically. Equivalently under just the condition $q_2=0$ the two plane derivatives of $c_3$ are arbitrary there. 
For $C$, away from the three points on $X$ with $x_0=x_3=0$ but still in $x_3=0$, one has $x_0\ne0$. At ordinary projected points the available constant from $c_3$ and the jets of $x_0q_2$ give independent first jets. Over each of the three prescribed projections use that $p$ can be chosen with the corresponding line through $p$ transverse to $X$, so the projection is étale there. At the three fixed basepoints we have the independent first derivatives from $q_2dx_0$, the binary multiple and the transverse derivative of $c_3$. Again none of these exceptional loci gives a discriminant divisor.

On the embedding open the singular-section incidence of each variety ($X$ or $\mathbf P^3$) is irreducible. At a general point of $X$ the plane projection is étale, so the plane quadratics used above suffice for a nondegenerate critical quadratic term on $X$. A nondegenerate critical term is available for the three-dimensional incidence by the ordinary conic contact just described. Thus the duals are hypersurfaces and in characteristic zero a general tangent hyperplane has one ordinary contact by biduality. The two dual hypersurfaces are distinct since their biduals have different dimensions. The rank-two discriminant at $p$ is different again, since it uses only the quadratic coefficients and its general conormal has zero cubic component. This proves the list, including irreducibility of the tangency divisor of $C$.

The ordinary new nodes of $G$ supply root directions spanning $J$. For smooth $G$ take a general Lefschetz pencil with axis condition, for example the pencil of $F,G$. Its surface vanishing cycles generate the kernel on $H_2$ to the total blowup. This follows by attaching the ordinary three-thimbles over a disc with the critical values. Adding a disc at infinity does not kill further $H_2$ since $H_1$ of the regular fibre vanishes. The kernel is exactly the perpendicular of $H_G$ since the restrictions of the two divisor generators are $H_G$ and $3H_G$. For a general $G$ the singular members of this pencil are new nodes away from the base curve. 
In the fixed-node case the resolution of $G$ is the blowup of the plane at the six intersections of the conic and cubic. This follows directly by resolving the linear equation for $x_0$ over the projected point. The exceptional root at the original node is $2h-\sum e_i$ and $H_G=3h-\sum e_i$ with $h$ the plane class. The common perpendicular is generated by the $e_i-e_j$, also after reducing at three. The intersections have full permutation monodromy. Indeed on a fixed general smooth conic the linear series contains $x_3$ times the complete quartic series on its normalization. It separates pairs and first jets off the two points on $x_3=0$, and has no basepoint there by the binary multiple. The incidence of ordered pairs of distinct roots away from those two points is an irreducible vector bundle over the ordered pair open. Thus the monodromy is doubly transitive. An ordinary double root away from the two points gives a transposition. One can impose that double root while avoiding the two points and retaining only simple other roots by the same quartic subsystem. The corresponding surface nodes are the ordinary new nodes. Their reflection lines are the differences $e_i-e_j$. This proves the assertion about $J$ in both cases.


## 4. Integral generation by all the divisorial vanishing cycles

The vanishing cycles of §3, transported to a fixed regular fibre along all possible paths, span $B/3B$ and hence $B$. In particular their projections span $S$. This assertion is over the whole affine parameter space. Keeping a single pencil of the form $G+bF$ would lose some of the necessary directions.

Here is a proof including the possible removal of codimension-two strata. Let $\mathscr W$ be the total family over the affine parameter space, using the persistent blowup in the fixed-node case. Work first on its smooth locus. On the finite-$s$ chart away from the fixed points and $p$, if present, the total space is an affine bundle over the product of $\mathbf A^1$ with $\mathbf P^3$ minus those finitely many points. Indeed evaluation on the linear parameter space is onto. Thus this open has zero third cohomology over $\mathbf F_3$. Restoring the finite-$s$ points over $T_0$ does not introduce degree-three classes since the removed locus has complex codimension two. The fixed fibre at infinity is a smooth divisor isomorphic to $X\times\mathcal V$, with zero first cohomology. In the blown-up case the exceptional divisor outside its vertex section is an affine bundle over the open $[r:s]\in\mathbf P^3$ with $r\ne0$, since $q_2(r)=0$ is one independent linear equation on the parameter. This smooth divisor again has zero first cohomology. The vertex section has codimension three and is smooth in the total space by the nonzero coefficient $-F(p)$ in the vertex chart. These statements and the Gysin sequence show
$$
                      H^3(\mathscr W^{\rm sm},\mathbf F_3)=0.
$$
The total space is smooth on the affine bundle and along the two restored divisors by the same local equations. Over a fixed basepoint the only singularities of the total space require the equality of the three derivatives of $G$ with $s^3dF$. They have codimension at least five in the total space.

Delete a closed subset $Z$ of codimension at least two in the base so only the regular fibres and the generic divisor situations of §3 remain. Write $\mathcal V^0=\mathcal V\setminus Z$ and $f:\mathscr W^0\to\mathcal V^0$ for the restricted proper family. Every fibre has dimension three, and over the generic point of every codimension-two component of $Z$ its support is irreducible and generically reduced. Indeed outside proportional cubics the rational function $G/F$ has value $-1$ under the divisor valuation at $X$, so the triple cover is integral. There is no extra vertical component from the common surface locus since $F,G$ are relatively prime. The persistent blowup has no extra three-dimensional component unless $q_2$ is identically zero, of codimension six. At a general point of each such fibre $f$ is smooth.

It follows that every class in $H^3(\mathscr W^0,\mathbf F_3)$ comes by pullback from $\mathcal V^0$. In the localization sequence the residue maps to the codimension-two components are injective since the original smooth total space has zero third cohomology. In degree three the target with support is one copy of $\mathbf F_3$ per such component by purity, removing higher codimensions first. These components correspond one to one to those in the base, and the pullback is the identity on their generators by smoothness at their generic points. The base has all the desired residue classes because $H^4(\mathcal V,\mathbf F_3)=0$. Thus the restriction from $\mathscr W^0$ to any regular fibre in degree three is zero.

Now suppose a linear functional on $B/3B$ kills all the vanishing cycles. It gives a global section of $R^3f_*\mathbf F_3$. Indeed away from the discriminants it is invariant by the Picard–Lefschetz formula and normal generation by the meridians, using simple connectivity of $\mathcal V^0$. At a discriminant divisor the cohomology of the singular fibre maps injectively to that of a nearby fibre with image the annihilator of the local vanishing cycles. This follows by replacing the Milnor fibres by cones, using their vanishing $H^2$. 
The extension is unique on transverse discs and is locally constant along each smooth divisor stratum, by the isolated singularity models. 

The section survives the Leray spectral sequence. The sheaf $R^2f_*\mathbf F_3$ is constant by the same cone description and the ambient divisor generators of §2. Hence the target of the second differential is zero by $H^2(\mathcal V^0,\mathbf F_3)=0$. The third target is zero since $R^1f_*=0$. No differential enters the base row because there is a section, obtained by fixing any geometric point of $X$ at infinity. Thus the section comes from $H^3(\mathscr W^0,\mathbf F_3)$, already shown to restrict trivially. This proves generation.


## 5. Tangency cycles in $S$

For the three nodes at a tangency let $a,\tau a,\tau^2 a$ be the transported vanishing cycles and let $w\in Q$ be the projection of $a$. Write $c=\pi_*a\bmod3\in D$, the image of $w$ in the sequence of §2. The same notation applies at the rank drop of the fixed node, with $c=0$. The three cycles have pairwise zero intersections. The meridian $\delta_w$ is a product of the commuting three Picard–Lefschetz transvections. Choose the direction of the loop for the plus sign. For $v\in Q_{\mathbf Q_3}$ it acts by
$$
 \begin{aligned}
 \delta_w v
    &=v+\sum_{j=0}^2 e(v,\tau^j w)\tau^j w\\
    &=v+\tfrac{\lambda}{2}
                 \big(e(v,\lambda w)-\lambda e(v,w)\big) w.        \tag{3}
 \end{aligned}
$$
In fact $\tau=(-1+\lambda)/2$ on this space. The difference from the identity has square zero. Also $e(w,\lambda w)=0$ by orthogonality of the three vanishing cycles, since the invariant projection of each cycle is the same. In $S$ the action reads
$$
            x\longmapsto x+e_Y(\bar x,c) w ,
              \qquad \bar x=\operatorname{pr}_D x.                 \tag{4}
$$
Indeed all $\tau^j a$ have the same image in $S$, and the sum of their pairings with a lift of $x$ is its pairing with $\pi^*\pi_*a$.

For each ordinary new node of $G$ let $r\in T$ be one of the matching spheres. The unimodular pair of §2 gives an orthogonal Eisenstein summand, with $e(r,\lambda r)$ a unit. The meridian acts on it by $-\tau^{\pm1}$ and trivially on its perpendicular, since the difference from the identity has image in the vanishing pair. In $S$ this gives
$$
                  x\longmapsto x-
                  2\frac{\beta_r(x)}{\beta_r(r)}r .               \tag{5}
$$
The formula follows by decomposing according to the unimodular plane in $Q$ and passing to its one-dimensional reduction. Both (4) and (5) apply to all conjugate meridians. In particular (5) uses the actual transported $r$, since its functional on $S$ need not be determined by its image in $N$ alone.

Let $\mathcal W\subset S$ be the set of all tangency vectors, including both signs. Its linear span $Z_1$ satisfies $S=Z_1+J$ by §§3–4. By irreducibility of the tangency divisor and the threefold action on its three nodes, $\mathcal W$ is one monodromy orbit up to sign. For this assertion even a single choice among the three cycles gives the same vector in $S$.

We claim $Z_1=S$. Suppose no $\beta_r$ pairs nontrivially with any $w\in\mathcal W$. Then
$N=(Z_1\cap N)+J$ is a sum of orthogonal subspaces because the $r$ span $J$ and on $N$ their functionals are just the symmetric form. The radical of $J$ in §1 would be orthogonal to all of $N$, impossible. Thus for some pair there is a nonzero product, and (5) puts that root in $Z_1$. All such root lines are one orbit by irreducibility of the ordinary new node divisor, so $Z_1$ contains $J$. This proves the claim.

In fact
$$
                  \mathcal W=\{w\in S:\bar w\ne0\}.               \tag{6}
$$
The nonorthogonality graph of the $c$ vectors in $D$ is connected. They span $D$ and comprise a single orbit up to signs. The monodromy on $D$ is generated by (4), since (5) and the fixed-node rank drop act trivially there. A transvection sends a vector either to itself or to one in its own component of this graph. There are no isolated zero projections since the vectors span $D$ and are conjugate. The graph on $\mathcal W$ is therefore connected as well.

For completeness use the alternating form on $S$ pulled back from $D$, with radical $N$. A spanning signed set with connected nonorthogonality graph and closed under its transvections contains every vector outside the radical. Start with a nonorthogonal pair. On its plane $E$ their transvections generate $\mathrm{SL}_2(\mathbf F_3)$ by elementary row operations. For $a\in E^\perp$ say $a$ is available if every $u+a$ for $0\ne u\in E$ belongs to the set. One such $u$ suffices. Zero is available, and for two available $a,b$ choose independent $u,v\in E$ with $(u,v)+(a,b)\ne0$ by the two choices of nonzero determinant. The sum $u+v+a+b$ belongs by a transvection, hence $a+b$ is available. Negatives are available too. The $E^\perp$ projections of all members with nonzero $E$ component are available. If a pure member $a\in E^\perp$ pairs nontrivially with an available $b$, adding $u+b$ shows $a+b$ and hence $a$ available. Traverse the connected graph and use spanning to conclude every $a$ is available. Finally a nonradical pure $a\in E^\perp$ is the sum of $u+b$ and $-u+a-b$ for $(b,a)\ne0$, so it too belongs. This proves (6). It also proves full symplectic monodromy on $D$, since all its transvections now occur.


## 6. Lifting the tangency directions to $M$

When $c\in L$ the vector $w$ lies in $T'$ and (3) acts trivially on $M$. Its first digit is
$$
                   v\longmapsto \tfrac12\beta(v,w)w .             \tag{7}
$$
Thus tangencies with $0\ne c\in L$ yield isotropic directions in $M$ whose images in $S_L$ are **all** vectors over nonzero $c$, by (6). We show that they give every isotropic lift of each such image.

Fix one ordinary new-node root $r$. For an arbitrary tangency $w$ in §5, formula (3) gives, on the actual vector $r\in T$,
$$
                  \delta_w r\equiv r+\tfrac12\beta_r(w)\lambda w
                                   \pmod{\lambda T'} .           \tag{8}
$$
Here $e(r,w)$ is integral and $\lambda w\in T$. We may use this formula even for $c\notin L$, because $\delta_w r$ is an actual transported root in $T$. For any prescribed nonzero $c\in D$ the pairing $\beta_r(w)$ can be arbitrary by (6) and by varying the $N$ coordinate along $r$. It follows that every $r+u$ with $u\in U$ is the reduction of a transported root. Each root reflection preserves $L$ since it acts trivially on $D$. Its action on $M$ is the orthogonal reflection in its reduction, by the same unimodular-plane computation as for (5).

Write $R_r$ for that reflection on $M$, $d=\beta(r,r)$, and $S_u=R_{r+u}R_r$. These products give
$$
  S_u x=x+\tfrac2d\big(-\beta(u,x)r+
                        \beta(r,x)u-\beta(u,x)u\big).
$$
Their commutators therefore act by
$$
             x\longmapsto x+
                 \tfrac4d\big(\beta(u,x)v-\beta(v,x)u\big)
                       \qquad (u,v\in U),                         \tag{9}
$$
up to reversal of the commutator. Indeed the difference $S_uS_v-S_vS_u$ is the indicated operator minus the identity, and these products preserve the pairings with $U$. For a given nonzero top coordinate $c\in L$, choose $u$ with $\beta(u,x)\ne0$ and $v$ arbitrary in the kernel of $c$ on $U$. This realizes every translation by that kernel. The isotropic lifts of the prescribed image form exactly such a coset since $U$ is totally isotropic and two is invertible. Applying these monodromies to the tangency vectors proves that (7) occurs for every isotropic vector with nonzero top coordinate.

## 7. The entire first digit

In any split coordinates $M=L\oplus N\oplus U$ for the two dual isotropic spaces the form is $2c(u)+q(n)$. Suppose a quadratic form $f$ vanishes on all isotropic vectors with $c\ne0$. For fixed $c\ne0,n$ vary $u$ on the affine hyperplane $2c(u)=-q(n)$. Polynomial coefficients of degree at most two in each variable are detected on $\mathbf F_3$. The pure $U$ quadratic term must vanish on every $\ker c$ and hence on all $U$ since $\dim L=10$. The linear coefficient of $u$ must be proportional to $c$ for every $n$. It is linear in $(c,n)$, so its $n$ component is zero and its $c$ component is a scalar. Subtract the corresponding multiple of the original form. The remaining quadratic form in $(c,n)$ vanishes whenever $c\ne0$, so is zero, by varying $n$ first and using homogeneity. Consequently the operators in (7) span a hyperplane of the self-adjoint endomorphisms, whose annihilator under the identification with quadratic forms is the line of the original form.

The square of an ordinary new-node meridian preserves $L$, is trivial on $M$, and has a nonzero rank-one first digit in the anisotropic root direction. Indeed its action on the unimodular plane is $\tau^{\pm1}$ and the complement is fixed. This last direction completes the span. The first digits of elements trivial on $M$ add, proving the claim of §1.

The generated algebra is full since all rank-one symmetric operators are present in the linear span. The assertion about the rational representation follows by lifting a basis of matrix words. Each first digit is the reduction of a matrix in the rational monodromy algebra preserving the integral lattice, namely $(\delta-1)/\lambda$. Thus the same words span all rational endomorphisms over the Eisenstein fraction field.

### Enlarging the protected field by the whole $D$

The meridians in (7) need not fix $D$. If the arithmetic argument asks for the **algebra** on the kernel of the $D$ action as well, use the difference of (7) on two vectors with the same nonzero $c$. The corresponding transvections agree on $D$ by (4), so the product with the second inverse is allowed. Its digit is the difference. A quadratic form annihilating these differences has constant value on the isotropic locus over each fixed $c\ne0$. The preceding hyperplane proof with $n$ varying shows that it is a multiple of the original form plus a form in $c$ only. The squared root meridian is trivial on $D$ and removes the first multiple. Thus the available span contains all symmetric tensors except the pure top-top tensors in these coordinates. The algebra generated remains full. For example the symmetric mixed tensors $c\otimes n+n\otimes c$ and $u\otimes n+n\otimes u$ together with $n\otimes n$ for an anisotropic $n\in N$ supply all maps into or out of the fixed line of $n$ by composition and subtraction. Here tensor notation identifies the second entry with its functional by $\beta$. Their products span every matrix.

The same meridians act trivially on the fixed surface data. For any proposed affine mark one must separately check the finite extension on which it is represented. If it is inflated from the fixed data, the second surface Picard action, $M$ and $D$, this last algebra conclusion applies directly. If only $M$ and the two Picard actions are needed, (7) and the squared root use no motion of either Picard system, so the full first-digit span applies.


## 8. A plane times a quadric

There is a second version in rank $22$. In this and the following sections write $h,q$ for variable affine forms of degrees one and two and use
$$
                        F s^3=h q .
$$
Write $H=(h=0)$, $Q_0=(q=0)$, $E=X\cap H$, $Z=X\cap Q_0$, $R=H\cap Q_0$ and $D_0=E\cap Z$. For general parameters these have genera $1,4,0$ and $D_0$ consists of six distinct points. No prescribed axis is imposed here.

**Conclusion.** For the resolution below the primitive lattice has Eisenstein rank $22$. Use a Lagrangian which is a sum of Lagrangians in the two curve factors of dimensions two and eight over $\mathbf F_3$. This can be done over a field of degree prime to three retaining the nontrivial cyclotomic sign. On the principally polarized quotient so obtained, the first digits on the geometric kernel of the mod-$\lambda$ representation generate the full matrix algebra. The assertion remains true on the kernel of the action on the whole mod-three homology of the two curves as well. These claims use no residual Picard description. As before, additional data of the mark would have to be checked. We give the proof since the new divisor where the plane is tangent to the quadric has a different local model.

### The resolution

Successively separate $h$ from $s$ by blowing up $(h,s)$, then $(h_1,s)$ on the chart $h=s h_1$, then $(h_2,s)$ on $h=s^2h_2$. Use strict transforms. These centres are the successive transforms of the indicated component, and the ideals are the unit ideal or invertible on the complementary charts. The finite-$s$ resolution has charts
$$
\begin{array}{c|cc}
 A & s=h t &q=F h^2 t^3\\
 B & h=u^2v,\quad s=uv & q=F u v^2\\
 C & h=u^3v^2,\quad s=uv & q=F v\\
 D'& h=s^3u &F=u q .
\end{array}                                                        \tag{10}
$$

These are identities in local bundle frames, with compatible transition functions. For general parameters the charts are smooth by transversality. To compare with the surface pencil, first blow up $Z$ and then the strict transform of $E$ in $\mathbf P^3$, giving $Y$. Its parameter is $b=F/(h q)$ and the fibre over infinity is $H_6\cup Q_0$, where $H_6$ is the plane blown up at $D_0$. Indeed on the chart $q=F v$ of the first blowup the inverse pencil parameter is $hv$. On the other chart $F=q w$ it is $h/w$ and the second blowup resolves that ratio. After cubic base change the chart $hv=s^3$ has the usual surface $A_2$ along $R$. Its resolution is (10) in the first three charts, with the last chart accounting for the other side of the second blowup. Thus the map to $Y$ has degree three. The fibre over $s=0$ is a chain consisting of $H_6,Q_0$ at the ends with two ruled surfaces over $R$ inserted. Neighbouring intersections are copies of $R$. The deck transformation acts trivially on the homology of all components and their intersections.


## 9. The integral topology for (10)

Away from the special reducible fibre the original surface pencil has only ordinary Lefschetz fibres. For instance fix a general $h$ and use the linear system spanned by $F$ and $h$ times the quadrics. Off $H$ the latter give all second jets and separate points, so the discriminant there has a general single ordinary node by biduality. Along the base $E$ smoothness of $E$ excludes singular points of a member with nonzero $F$ coefficient. A general line through the smooth member $F$ is transverse off the special hyperplane by separability of projection from $F$. The total Euler characteristic of $Y$ is $4+\chi(E)+\chi(Z)=-2$. The special fibre has characteristic $9+4-2=11$, while a smooth cubic surface has characteristic $9$. Thus there are $22$ ordinary critical values, all different from $0,\infty$.

Remove the special fibre on both total spaces, writing $Y^\circ,W^\circ$. Over the two affine bases the map of parameters is $b=a^3$ with $a=1/s$. In $Y^\circ$ use paths from $0$ to all ordinary critical values which meet only at their starts. The regular fibre at $0$ is $X$. The long exact sequence of attaching the three-thimbles identifies $H_2(Y^\circ)$ with the quotient of $H_2(X)$ by the vanishing cycles and $H_3(Y^\circ)$ with their relations. The same argument upstairs uses the three lifts of each path. Every lifted thimble has the same boundary on $X$ as its image, up to orientation. Consequently
$$
 H_2(W^\circ)\simeq H_2(Y^\circ),\qquad
             H_3(W^\circ)\twoheadrightarrow H_3(Y^\circ).
$$
For the second assertion lift any relation using one lift of each path. Equivalently it is the surjection of kernels of the boundary matrices with the upstairs columns repeated three times.

For either special fibre $D_f$ one has $H^3(D_f)=0$ and $H^4(D_f)$ free of rank equal to the number of components. Indeed the components are rational and the double curves are rational. The difference map on degree-two classes onto the degrees along the double curves is surjective. At an end a hyperplane or a ruling supplies a unit degree at three, and on each intervening ruled surface a fibre pairs by one with the adjacent section. Proceed along the chain. Mayer–Vietoris gives the assertion. By duality with supports the relative homology in degree $i$ for restoring $D_f$ is $H^{6-i}(D_f)$. It follows that $H_2(Y^\circ)\hookrightarrow H_2(Y)$ with free quotient of rank two and $H_3(Y^\circ)\to H_3(Y)$ is onto. We used $H_1$ of the affine pencil total space equal to zero by the thimble description. Since $H_2(Y)$ is free of rank three by blowup, $H_2(Y^\circ)$ has rank one. The analogous sequence upstairs gives
$$
     H_2(W)=\mathbf Z_3^5,\qquad
                 H_3(W)\twoheadrightarrow H_3(Y).
$$
In particular $H_3(W)$ is torsion-free. These arguments also give global generators for degree-two cohomology modulo three, namely the hyperplane and the four special components.

By stratifying according to the two branch fibres and correcting the two inserted ruled surfaces we have
$$
                  \chi(W)=3(-2)-2(9+11)+2\chi(R)=-42 ,
                      \qquad b_3(W)=54.
$$
On $H_3(W^\circ)$ of rank $66-6=60$ the invariant rank is $22-6=16$ by the three copies of the thimbles. The kernel of the surjection to $H_3(W)$ has rank six and is invariant, since it comes from $H^2(D_f)$ with trivial deck action. Thus the invariant rank downstairs on the resolved $W$ is ten, exactly accounted for by $\pi^*H_3(Y)$. This proves the norm identity on $H_3$ by the projection formula and adjunction.
 The threefold form space vanishes by restriction to a smooth fibre, where its restriction as a canonical section lies in the zero space of canonical sections of the cubic surface. All the lattice conclusions of §2 therefore apply with
$$
      n=22,\qquad D=D_E\oplus D_Z
        =(H_1(E)\oplus H_1(Z))/3,\qquad \dim N=12 .
$$
Here $Q$ without a subscript continues to denote the lattice and $Q_0$ the quadric surface. The two summands of $D$ are orthogonal by the successive blowups. The construction of the intermediate lattice requires only this decomposition and (2).


## 10. Five kinds of ordinary meridian

The divisorial degenerations of (10) are the following, with all unspecified incidence conditions general.

1. The plane is tangent to $X$, giving three ordinary nodes of $W$ away from the other branch.
2. The quadric is tangent to $X$, giving the same type.
3. The quadric acquires an ordinary node away from $X,H$, giving a threefold $A_2$.
4. The smooth conic $R$ is tangent to $X$, so two points of $D_0$ coalesce. The singularity on $W$ is again an $A_2$. In coordinates $h,q,z$ take $F=a h+b q+z^2+\cdots$ with $ab\ne0$. Chart $D'$ gives $u q=F(s^3u,q,z)$, with a singularity at $u=b$. The pair $u-b,q$ is nondegenerate, and the other leading terms are $z^2$ and $ab s^3$. The displacement of the constant term smooths it simply.
5. The plane is tangent to the smooth quadric at a point away from $X$. After absorbing a cube root of the local unit $F$ into $s$, take $q=b h+xy+\cdots$ with $b\ne0$. The only singularity of the resolution is in chart $B$ at $u=v=x=y=0$. It is the threefold $D_4$ with equation
$$
                    xy+u v(bu-v)=0
$$
up to higher terms, and the deck action on $(u,v)$ is scalar $\zeta^{-1}$. In particular its primitive local monodromy has order three. The next section verifies the needed integral assertion for this type.

The list follows directly from (10) at strata of a normal crossings arrangement of three hypersurfaces. Failure of normal crossings generically means an ordinary singularity of the quadric, an ordinary tangency of one pair, or linear dependence of the three differentials at an ordinary contact of the conic with $X$. All five corresponding divisors are irreducible. For the pair tangencies use biduality for the indicated linear or quadratic embeddings, and for the quadric singularity use the determinant. 
For type 4 choose a general plane first. Its smooth cubic section is embedded by the conic series and the tangent incidence for varying quadrics is irreducible with a general ordinary contact. Equivalently use the bundle incidence of a point of $X$, a plane through it other than its tangent plane, and a quadric whose restriction to that smooth section has a double zero. These descriptions also show the divisors are distinct. At a general type 5 singularity the coordinates can be taken exactly in the split quadratic model for the relevant vanishing cycles. For example after the two transverse quadratic variables have been split off, the remaining ordinary triple of smooth branches has distinct tangent directions and can be straightened, or one may use the explicit specialization in §11.

The universal total family over all affine $h,q$ has zero $H^3$ with $\mathbf F_3$ coefficients. In chart $A$ it is an affine bundle over a line bundle on $\mathbf P^3$ times the space of linear forms. The equation fixes one independent evaluation of the quadric. Add the other charts in order. Chart $B$ adds $u=0$ with $h=q=0$ at the projected point, and $v$ arbitrary. Chart $C$ adds $u=0$ with $h=0,\ q=Fv$. Chart $D'$ adds $u=0$ with $h=F=0$ and $s$ arbitrary. Finally restore infinity. Each added locus is a smooth divisor of zero $H^1$, being an affine bundle or a sequence of such bundles over $\mathbf P^3$ or $X$. Smoothness of the total space follows from the independent evaluations and, in chart $D'$ at $u=q=0$, smoothness of $F$. Gysin gives the claimed vanishing.

We can discard the zero forms and the pairs sharing a linear factor first. These have codimension at least four in the base, and their inverse images have codimension at least two by (10), so restriction on $H^3$ is injective but could in principle create classes at codimension two. In fact the inverse images have codimension at least three. For $h=0$ with a nonzero general $q$ the largest fibre dimension is four by (10). 
All remaining discarded strata have codimension at least six and fibre dimension at most five. For relatively prime nonzero $h,q$ the finite-$s$ charts have dimension three on each fibre of the parameter space. The cover is generically integral by the valuation at $X$ of $h q/F$. Loci over the pair intersections do not give additional three-dimensional components. Over a point in a pair intersection the fibre of the projection to $\mathbf P^3$ has dimension at most one by (10), and those intersections have dimension one. Thus §4 applies again and the divisorial vanishing cycles generate $B/3B$. In applying the Leray proof one uses the five global degree-two generators of §9.

The cycles of types 1,2 project modulo three to $D_E,D_Z$ respectively by support near the corresponding curve degeneration. For instance for type 1 their projection to the contribution of $Z$ is zero by using a ball disjoint from $Z$. The projections of types 3 and 5 are zero by support off $X$. For type 4 the base $Y$ stays smooth in a family, because $E,Z$ stay smooth and the successive blowups have smooth centres. More explicitly the strict transform of the second curve under blowup of the first is unchanged as a curve, since the intersection divisor is Cartier, even at contact. Thus the projected vanishing homology in $H_3(Y)$ is zero. This also follows since the deck action has no invariant on the local $A_2$.


## 11. The $D_4$ meridian and its interaction with a quadric node

Choose the plane through the vertex of a general quadric cone with vertex off $X$, with two distinct ruling directions in that plane. Locally absorb the cubic unit $F$ into the variable $s$ and use
$$
      h=z,\qquad q=xy+z^2+a z+b .
$$
These are actual affine quadratic deformations of that cone. Choose $a$ small and nonzero. The two relevant critical parameters are $b=0$ of type 5 and $b=a^2/4$ of type 3. The other intersections with $X$ can be taken ordinary throughout a small neighbourhood because the vertex is off $X$ and the two ruling lines may be taken transverse to $X$.

In charts $A,B$ the equations are $xy+f=0$, with
$$
 \begin{aligned}
       f&=z^2(1-t^3)+a z+b \\
        &=u(u^3-1)v^2+a u^2v+b ,
       \qquad u=1/t,\quad v=zt^2 .
 \end{aligned}                                                       \tag{11}
$$
The plane curve $f=0$ in this line bundle chart has a smooth projective completion of genus one for general $b$. Indeed its discriminant as a quadratic in $v$ is
$$
                   u\big((a^2-4b)u^3+4b\big) .
$$
There are four simple branch points, with the missing points filled by the smooth double cover. Along a path with $b/a^2$ interior to $(0,1/4)$ the completions and the affine curves are locally topologically trivial. The omitted points are the branches at infinity in the fibre over $u=0$ and $u^3=1$, distinct throughout this path. In chart $A$ the type 3 singularity is a plane cusp at $t=0,z=-a/2$ before adding $xy$. At type 5 the curve germ in chart $B$ at zero is an ordinary triple. It is $u v(u-v+u^3v)$ up to the two nonzero scalings when $a=1$. 
The general small $a$ is equivalent by rescaling. Substituting $(1-u^3)v$ for $v$ and absorbing the remaining unit by a simultaneous cube-root scaling gives a homogeneous triple equivariantly for the scalar action of $\tau$ on $u,v$. Thus on its Milnor curve the deck action fixes each boundary circle in homology, and on the genus-one quotient it acts by a primitive cube root. For the latter assertion the homogeneous Milnor curve is a degree-three cyclic cover of the direction line punctured at three points. Its smooth completion has genus one and quotient of genus zero. The intrinsic dimension of its first homology before completion is four, with radical the two independent boundary loops. The local cusp similarly has genus one and one boundary circle. In both cases the Milnor curve has a pair of cycles with intersection one, and its image surjects integrally onto the homology of the nearby compact genus-one curve. This follows by preserving intersection, since two cycles with intersection one already form a symplectic basis in genus one.

Here is the intersection comparison for the threefold cycles. For a two-chain in the $(t,z)$ or $(u,v)$ surface bounded by a loop of $f=0$, take the circle $|x|=|y|$, $xy=-f$ over the chain, collapsing it on the boundary. This is the double suspension of the loop. It can be used with the Milnor loops, taking bounding chains in small balls at the respective singularities, then transporting the chains along the indicated path. For the transport, truncate the line bundle at a sufficiently large fibre radius. The branches near fibre infinity over the four missing points are graphs in the inverse fibre coordinate with parameter, by (11). Thus one can choose a smooth isotopy of the truncated pair along compact subintervals of the path. All compact chains needed for this construction can be taken in the original coordinate neighbourhood. Indeed scale $z=aZ_1,v=aV_1,x=aX_1,y=aY_1,b=a^2B_1$ and work first for $a=1$ on a fixed compact set including the two local Milnor balls and transport between nearby regular parameters. In both charts the original $x,y,z,s$ then become uniformly small as $a$ tends to zero.

Two suspended cycles have intersection, up to overall sign, equal to the intersection of their boundary loops on the curve. To check it, take transverse boundary loops and arrange the bounding chains to have radial collars in the normal $f$ coordinate. Perturb interiors transverse to the curve with the finite interior intersection sets disjoint from each other and from the other boundary. For the second cycle use $|x|=d|y|$, $d>0$, $d\ne1$. There are no intersections off the curve. At each crossing on the curve the two radial collars give real planes $y=\alpha\bar x$ and $y=\alpha'\bar x$ in the two complex suspension coordinates, with different absolute coefficients. They intersect transversely with common sign relative to the oriented boundary intersection. This last sign is independent of the phases by continuity. Transverse interior hits of the curve cause no boundary of the suspended chain, since the collapsing circle produces a closed cone there. This proves the comparison. The construction is compatible with the deck action, which preserves the circle orientation.

In the threefold Milnor fibre of the triple singularity, the rank is four by the Jacobian algebra. The invariant rank is two. For example use the equivariant Lefschetz number on the local Milnor fibre. Its fixed locus is the annulus $xy=\mathrm{constant}\ne0$, of Euler characteristic zero. Hence the trace on degree three is one and the stated multiplicities follow. This invariant part maps to zero in $B$ by the norm identity and support in a ball away from the branch curves on $X$. The remaining rational image has rank at most two. By the intersection comparison it contains a unimodular pair, so it is precisely an integral unimodular plane. The meridian acts as $\tau$ or $\tau^{-1}$ on this plane by the weighted homogeneous model. The simultaneous minus on $x,y$ occurring under a half rotation of the quadratic coordinates is isotopic to the identity by opposite rotations. The orthogonal complement is fixed since the variation has image in the local vanishing homology. Thus type 5 gives an anisotropic rank-one first digit and acts trivially on $S$.

Finally, one may choose cycles of the two local Milnor curves with equal classes in the compact genus-one curve, using the integral surjections proved above. 
Take a primitive such class generating over $\mathcal O$ after completion. On the rank-two unimodular symplectic plane its pairing with its deck difference $\lambda$ is a unit, since a generator and its $\tau$-translate are a $\mathbf Z_3$-basis. The same cross pairing therefore holds between the lifted cycles of the two singularities. This proves that a type 5 root and a type 3 root pair nontrivially modulo three. Both directions are in $T$ and the pairing is independent of the Lagrangian chosen.


## 12. Interactions at a threefold $A_5$

The following three pairings are nonzero for suitable choices of paths to the indicated meridians.

* A type 3 root pairs with a type 2 tangency vector.
* A type 4 root pairs with a type 1 tangency vector.
* A type 4 root pairs with a type 2 tangency vector.

Here and below for a root $r$ and the tangency projection $w$ the assertion means $\beta_r(w)=e(r,\lambda w)\ne0\bmod3$ in the notation of §5.

For the first choose a vertex of a quadric cone at a general point of $X$ away from $H$, with a nondegenerate restriction of the tangent cone to the tangent plane. Taking $z=F$, the local family becomes
$$
                     x^2+y^2+z^2+a z+b=z s^3 .
$$
For the second let the plane have ordinary tangency to $X$ at a general nonparabolic point, and take the quadric transverse there with its tangent direction on $X$ nonisotropic for the quadratic term. Use
$$
                F=x,\qquad q=y,\qquad h=x+y^2+z^2+a y+b .
$$
Chart $D'$ gives
$$
                 u y+y^2+z^2+a y+b=s^3u.
$$
For the third take the quadric tangent to $X$ and the plane transverse in the same manner, interchanging $h$ and $q$ in these equations. Chart $C$ gives
$$
       x(1-v)+u^6v^4+z^2+a u^3v^2+b=0
$$
near $v=1$, where $s=uv$. These normal forms are analytic ones. In the first case split off the two transverse quadratic variables by the Morse lemma with parameters, and use Weierstrass preparation in $z$. In the other two cases first rescale $x$ by a unit to isolate the summand $x$ in the tangential branch equation. Complete the square analytically in $z$ on $x=0$ and prepare the remaining quadratic in $y$. Units in the branch equations can be absorbed into $s$, as an analytic cube root exists locally. The charts are compatible because the blowup ideals are unchanged by multiplying these generators by units.
The parameters $a,b$ have independent first variations by the transverse linear and constant terms of the moving form. In particular these are actual two-parameter slices. The general point and remaining forms may be chosen with all other contacts ordinary or absent. In the plane-tangent case the tangent section of a general point is irreducible with a single ordinary node. In the quadric cases the available quadrics through a point with the prescribed first-order condition are free away from that point, so the remaining transversality follows by Bertini and general choice of the plane.

In each case split off the three nonsingular quadratic variables. The remaining one-variable function has the form
$$
                       (s^3-A)(s^3-B)
$$
up to a scalar, using the appropriate local cubic coordinate. In the last chart the value on $v=1$ gives the function directly, as $x$ pairs with $v-1$. Choose $0<A<B$ sufficiently small. For the first case sending the inner radius to zero gives a type 3 singularity, whereas the equality of the radii gives type 2. In the second and third cases the inner collapse is type 4, whereas the equality of radii gives type 1 and type 2 respectively. These descriptions follow by $b=a^2/4$ or $b=0$ in the displayed first normal form and by $b=0$ or $a^2=4b$ in the other two.

Use a matching sphere over a side joining two adjacent inner roots and another over a radial segment from the first inner root to its outer companion. These are the root and one of the triple tangency spheres. Of the two rotations by $\tau,\tau^{-1}$ of the second sphere, exactly one shares an endpoint with the side. Its intersection is a unit by the local real-plane calculation of §2, while the other is disjoint. This proves all three pairings, since $\lambda$ removes the invariant projection of the tangency sphere.


## 13. Full algebra for the plane and quadric

For $i=E,Z$ write $\mathcal W_i$ for the signed set in $S$ of type 1 and type 2 tangency vectors respectively, and $Z_i$ for its span. By §§9–10 and the vanishing-cycle generation, their images span $D_i$. Each set is one orbit up to sign and projects to nonzero vectors. The transformations (4) still hold at these triple nodes. They generate the monodromy on each $D_i$, acting trivially on the other summand. The remaining three types act trivially on $D$. Hence the connected-graph and plane argument of §5 applies separately and gives
$$
       \mathcal W_i=\{w\in Z_i:\bar w\ne0\},\qquad
       \operatorname{im}\Gamma|_D=\operatorname{Sp}(D_E)\times
                                      \operatorname{Sp}(D_Z).
$$
In particular one may take $L=L_E\oplus L_Z$ as in §8 with field-degree and sign assertions by the argument of §2.

A type 3 root $r$ belongs on reduction in $S$ to $Z_Z$. In fact (5) and the first interaction of §12 put the root there by taking a difference of two members of $\mathcal W_Z$. This holds for every transported type 3 root by irreducibility. Likewise each type 4 root belongs to both $Z_E$ and $Z_Z$. The span of $Z_E,Z_Z$ and the type 5 directions is all of $S$ by generation. It follows that $S_L$ is spanned by the type 5 directions and the tangency vectors over nonzero $c\in L_i$. To see this, write an element of $S_L$ as a sum from the three types of spaces. Since the type 5 directions have zero projection and the two $D_i$ are separate, its summand in $Z_i$ must project into $L_i$. Vectors there over nonzero $c\in L_i$ span that preimage, by adding and subtracting a lift of any fixed nonzero such $c$.

The directions available on $M$ as rank-one first digits now include the following.

* All type 3,4 and 5 roots, by squared meridians of the first two sorts and the meridian itself for type 5.
* The tangency $w$ over each nonzero $c\in L_i$, by (7).
* All directions in $U_i=D_i/L_i\subset U$. For $c\notin L_i$ use $\delta_w^3$. Since the variation squares to zero, (3) gives
$$
         (\delta_w^3-1)v=
              \tfrac{\lambda}{2}\big(e(v,\lambda u)-\lambda e(v,u)\big)u,
                         \qquad u=\lambda w .
$$
Here $u\in T$ and its image in $U$ corresponds to the class of $c$.

These directions span $M$ by the preceding description of $S_L$. Their nonorthogonality graph is connected. Within either $i$ the top and bottom directions connect by the perfect pairing of $L_i$ with $U_i$. Each type 3 root links to the $Z$ group because one may vary a lift over the same $c\in L_Z\setminus\{0\}$ by its root class in $Z_Z$, changing $\beta_r$ by a unit. Likewise each type 4 root links to both groups, so those groups are joined. Each type 5 root links to a type 3 root by §11 and conjugation. Products of the corresponding rank-one symmetric operators along paths yield a spanning set of rank-one matrices with independent input and output directions. This proves fullness.

### On the kernel of $D$ as well

For clarity we verify this stronger algebra assertion separately. The root directions and bottom directions above already use meridians or powers trivial on $D$. For two tangencies with the same $c\in L_i$, the difference of their two operators in (7) is still available by taking a product with the second inverse. Let $\mathscr A$ denote the unital algebra from the kernel of $D$ and $M$, and let $r$ be a fixed type 4 root. Write $P_v$ for $x\mapsto\beta(v,x)v$.

We show $\mathscr A r=M$. By (8), for each $i$ the operators $P_{r+u}$ for every $u\in U_i$ come from transported type 4 roots. The needed pairings in (8) may be varied by the root in $Z_i$ keeping the projected $c$ unchanged. Since $\beta(r,r+u)=\beta(r,r)\ne0$, the space $\mathscr A r$ contains $U$.

Now let $w$ be any of the indicated tangency vectors over $0\ne c\in L_i$. Choose another $w'$ over the same $c$ with $\beta(r,w')\ne\beta(r,w)$, possible again by adding the root in $Z_i$ before lifting to $M$. Apply $P_w-P_{w'}$ first to $u\in U_i$ with $\beta(w,u)=\beta(w',u)\ne0$, then to $r$. The two outputs span $w,w'$ since the two pairings with $r$ differ. Thus every such tangency vector belongs to $\mathscr A r$. The other roots follow by applying their own operators, using the nonorthogonal links already proved. This gives the asserted equality. The algebra is closed under adjoint, since the generating digits used here are self-adjoint. The products $A P_r B^\dagger$ therefore span all matrices as $A,B$ vary. This proves the stronger assertion and, as in §7, the absolute irreducibility over the rational Eisenstein field.
