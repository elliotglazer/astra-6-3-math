> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 4876–5009*

## 189. Any cocycle lifting the fixed degree class has maximal order

Equations (174) and (176) give a class
$$
             \alpha=[u_n\bmod3]\in H^1(k,R_1),\qquad
                        \partial(u_n\bmod3)=\delta P\bmod3 .
$$
Its identification here is at the level of the fixed surface and node cycle of the pencil. We record an obstruction to lifting it by classes of small order. Suppose every closed point of $S$ has degree divisible by three. Then **every cocycle $v$ in $R_j$ lifting $\alpha$ has cohomology class of order exactly $3^j$**, for every $j\ge1$ for which such a lift exists. This includes $j=1$, so $\alpha\ne0$.

First recall the degree test of [hecke-point, §4.2](hecke-point.md) with arbitrary modulus $m=3^j$. For a Galois-invariant curve-function chain modulo $m$, any invariant integral lift of its divisor on the surface has degree divisible by $3m$. To prove it, choose one geometric curve per orbit and take the normalization over its field of definition. For the invariant divisor of the function modulo $m$, choose an invariant integral lift $W$ on that normalization by using coefficients constant on orbits. Write $W=\operatorname{div}a+mD_0$ with $a$ representing the invariant function class modulo $m$. Then $[D_0]$ is invariant since each Galois difference of $a$ is an $m$th power. If the curve orbit has size divisible by three the transfer of $\deg W$ is already divisible by $3m$. Otherwise the normalization has all closed-point degrees divisible by three over its field, hence genus one modulo three by its canonical divisor. If $\deg D_0$ were prime to three, its descent obstruction is killed by $m$ and also by the dimension of the section space of a sufficiently large positive tensor power with exponent one modulo $m$, after changing sign if needed. This dimension is prime to three by Riemann–Roch. Determinant descent then gives a genuine divisor of degree prime to three, impossible. Thus the transferred degree is divisible by $3m$ in this case as well. Push to the surface and sum. Changing the invariant lift of the divisor on the surface changes its degree by a multiple of $3m$. Powers of two in denominators can harmlessly be cleared.

Now alter $v$ by a coboundary to agree with $u_n$ modulo three, using surjectivity of $R_j\to R_1$. If $3^{j-1}v=\delta w$ in $R_j$, then the chain
$$
                         3^{j-1}P-\partial w
$$
is invariant modulo $3^j$. By (177) its divisor has invariant integral lift
$$
                            3^{j-1}\,4\sum_{\rm nodes}[p].
$$
The degree is $3^{j-1}\cdot48$, of three-adic order exactly $j$, contradicting the required order $j+1$. This proof avoids assuming that a torsion class killed by three must have zero reduction in Galois cohomology.

A consequence is that over **any** extension of degree with three-adic order $r<j$, the restricted class of $v$ has order at least $3^{j-r}$, by corestriction. In particular the basepoint cubic extension must retain order at least $3^{j-1}$ on the negative input, even though the original marked Picard cocycle is zero there.


## 190. The cancellation in the straightforward division argument

Combining §§187–189 gives a sharp requirement on a possible alternative primitive. If $z_n=\delta w$ globally, then
$$
                   v=u_n-3w,\qquad \delta v=0                      \tag{178}
$$
lifts $\alpha$. On a negative input every such $v$ must have the full order $3^n$, and order at least $3^{n-1}$ even after adjoining the distinguished basepoint. In particular for $n\ge2$ a primitive $w$ for which the restriction of (178) there has order at most $3^{n-2}$ would suffice for a positive answer. Even without a primitive for $z_n$, the corresponding assertion holds if one makes a correction $c$ with $\delta c=3z_n$ and $c\bmod3$ a coboundary.

The apparent easy way to get this correction from $U^\dagger U=3$ fails. Applying that identity and replacing both rotated function cocycles by vertical functions plus the coboundary of $F_i$ gives **exactly** $u_n$ by (173)–(174). Its reduction modulo three accounts for the entire class $\alpha$, so subtracting this primitive leaves zero and loses the sought degree. Vanishing of the two-cocycle over the basepoint field likewise does not show that the restriction of the corrected one-cocycle in (178) has small order. The two are different cohomology classes. This is one difficulty with using arbitrarily deep ordinary Selmer lifts at moving pencils to divide an obstruction on the fixed surface.


## 191. Independence of the pencil and comparison with a fixed plane cubic

The degree class occurring in §189 is in fact independent of the pencil after pushing from $S$ to $X$. Here and below the geometric surface coefficient group is formed from the common function field. On $\bar X$ the mod-three Gersten sequence
$$
  0\longrightarrow R_1 \xrightarrow{\partial}
       \bigoplus_{\bar C\subset\bar X}
             \bar k(\bar C)^\times/\bar k(\bar C)^{\times3}
       \xrightarrow{\operatorname{div}}
               \mathbf F_3[\bar X^{(2)}]
       \xrightarrow{\deg}\mathbf F_3\longrightarrow0               \tag{179}
$$
is exact by geometric rationality. For instance one may use the Gersten computation on the projective plane, with the blowup formula for the cycle module of Milnor $K$-theory modulo three. The extra degree-one cohomology of the group on blowing up a geometric point is $\bar k^\times/\bar k^{\times3}=0$. Equivalently use the coniveau sequence, the vanishing of geometric Brauer and third étale cohomology, and the degree isomorphism for the zero-cycles. The same argument works modulo $3^j$.

Define $\alpha_X$ to be the image of the rational zero-cycle $H_X^2$ modulo three under the connecting map in (179), where $H_X$ is the hyperplane class. It can be computed using any two hyperplanes with a proper intersection. A rational equivalence over the ground field gives a Galois-invariant curve-function chain and hence does not alter the image. The twelve nodes of an ordinary pencil on $X$ are cut out by the two polar quadrics corresponding to a basis of its axis: precisely at such a point the tangent plane contains the axis. The ordinary conditions give twelve distinct points, already the full intersection number. Consequently the fixed part of (177) on $X$ is rationally equivalent to $16H_X^2$. This proves
$$
                              \alpha=\alpha_X
$$
over the pencil field, with the common sign convention of §188. In particular on the original ground field the class is nonzero if every closed point has degree divisible by three, by the argument of §189 applied directly to $H_X^2$ of degree three.

Conversely when there is a point take an ordinary pencil through a rational point as in [conductor_three, §20](conductor_three.md). Its distinguished class vanishes and one can take a rational origin. In (177) use one pair of rationally defined moved representatives over this field, with the anti functions normalized by the origin, so $P$ is invariant. Thus $\alpha_X=0$. One can alternatively use the tangent cubic at a general rational point. Choose a general tangent line in this tangent plane through the point so its section is twice the point plus a rational residual point on the integral tangent cubic. Its normalization is a projective line, and the pullback of the singular point consists of a divisor of degree two rationally equivalent to twice the residual point. Hence $H_X^2$ is divisible by three in the Chow group. For cubic surfaces over $\mathbf Q$ the two directions, using the degree theorem, give an exact criterion in the infinite coefficient group $R_1$.

For a fixed smooth plane cubic $C\subset X$ let $O$ be a geometric flex. The degree-zero class $gO-O$ on $C$ is a three-torsion cocycle. There is a canonical equivariant map
$$
                 \operatorname{Jac}(C)[3]\longrightarrow R_1
$$
taking a degree-zero divisor class represented by $V$ to the unique element whose residue is the function on $C$ with divisor $3V$, modulo cubes, and with all other residues zero. This follows immediately from (179) and the divisibility of geometric constants. The image of the flex cocycle is $-\alpha_X$: use on $C$ a function of divisor $H_X|_C-3O$ to lift $H_X^2$ in (179). Thus these quite different curves yield the same obstruction in the coefficient field of the surface. There is no reverse projection of Galois cohomology asserted here. Even an insoluble individual plane cubic can map to the zero class on a soluble surface.


## 192. The residue of every high lift has a prescribed exact order

There is a sharper conclusion than §189. Let $B_j$ denote the curve-function term of (179) with modulus $3^j$. If the surface has no closed point of degree prime to three and $v\in H^1(k,R_j)$ reduces to $\alpha_X$, then
$$
                 \operatorname{ord}(\partial v)=3^{j-1}
                              \quad\hbox{in }H^1(k,B_j).             \tag{180}
$$
The upper bound holds because the residues of a representative reduce to $\delta P$ modulo three for a chain $P$ lifting $H_X^2$ modulo three. After lifting that chain to $B_j$ and subtracting its coboundary, all residue values are multiples of three. For the lower bound take $j\ge2$. If $3^{j-2}\partial v=\delta Q$ for $Q\in B_j$, then $\operatorname{div}Q$ is invariant modulo $3^j$. Choose an invariant integral lift $D$ of its divisor there. As a geometric divisor of a chain has degree zero modulo $3^j$, the degree of $D$ is divisible by $3^j$. But
$$
               Q-3^{j-2}P \quad\text{is invariant modulo }3^{j-1}.
$$
Its divisor has invariant integral lift $D-3^{j-2}H_X^2$ of degree **not** divisible by $3^j$, contradicting §189's chain test at modulus $3^{j-1}$. This proves (180). The same proof applies over any common ground field on which the index is still divisible by three.

In particular if $w$ is as in (178), then $\Gamma=J+\partial w$ is a cocycle in $B_n$, with
$$
                \partial[v]=-3[\Gamma],\qquad
                \operatorname{div}\Gamma=\delta Z .
$$
For $n\ge2$, some individual curve orbit of $\Gamma$ must have order exactly $3^n$ in its first cohomology. This follows from (180), the exponent of $B_n$, and the direct sum over orbits. The cochain has only finitely many such components at each fixed level by continuity. Thus arbitrarily deep lifts which do not solve the surface problem would force arbitrarily high order already among the curve-function classes. The same conclusion survives transfer from varying fields: for a finite extension of degree prime to three where the lift is constructed, corestrict the cocycle and multiply by a unit giving the inverse of the degree modulo three. The reduction is then the original $\alpha_X$ by §191 and the projection formula. Equation (180) applies to the transferred residues.

For a fixed reduced geometric boundary $D$ closed under Galois, the support piece $R_j(D)$ is a finite module. More explicitly the residue orders on the branches at the finitely many singular points of $D$ give an exact sequence
$$
  0\longrightarrow\bigoplus_i\operatorname{Jac}(\widetilde D_i)[3^j]
    \longrightarrow R_j(D)\longrightarrow L_j(D)\longrightarrow0.
$$
Here $L_j(D)$ is the group of branch weights modulo $3^j$ summing to zero at each singular point and on each normalized component. Away from the singular points there is just one branch and its weight must be zero. Every such tuple occurs, since a divisor of degree zero modulo $3^j$ is divisible in the geometric Picard group by $3^j$ after accounting for its degree. The kernel is the stated Kummer group on each normalization. This identifies exactly where an attempted bounded-support transport would have to operate. Nothing in the high-lift construction places the residue classes in one fixed finite list of curves.



## 193. Every finite Galois quotient of the surface coefficient kills the class

A severe restriction on fixed-target transfer follows from (179). For every finite discrete Galois module $M$ and every equivariant homomorphism
$$
                         R_1\longrightarrow M
$$
the induced image of $\alpha_X$ in $H^1(k,M)$ is zero. This holds even when the index is three. More strongly $\alpha_X$ dies in the cohomology of **every open-subgroup coinvariant quotient** of $R_1$, using normal open subgroups so that these are Galois modules. In particular a compatible linear transfer to a fixed finite target defined on the full surface group cannot recover the degree obstruction.

Here is the proof. Enlarge any chosen finite Galois extension $K/k$ so it splits the 27 lines. Put $H=G_K$. The residue injection $R_j\hookrightarrow B_j$ splits as a map of $H$-modules, for every $j$. Indeed choose the blowdown $X_K\to\mathbf P^2_K$ of six skew lines, and affine coordinates $x,y$ on its target. Project to the summands corresponding to the strict transforms of the integral affine curves dominating the $x$-line. The resulting map from $R_j$ is an isomorphism by the Bass–Tate residue sequence for $\bar k(x)(y)$ and $K_2^M(\bar k(x))/3^j=0$ by Tsen and the degree-two norm-residue theorem. All these summands and the projection are taken jointly and equivariantly for $H$. In particular
$$
          (R_j)_H\to (B_j)_H
$$
is injective. Also $Z^0_j\to Z_j$ stays injective on $H$-coinvariants for the geometric zero-cycle groups modulo $3^j$, since $X(K)\ne\varnothing$ and the degree map splits over $H$.

Represent $H_X^2$ by the line section consisting of a single degree-three point that remains irreducible over $K$. Such lines exist by Hilbert irreducibility applied to projection from a rational point outside $X$ and the fixed extension $K/k$. The finite map $X\to\mathbf P^2$ has degree three and $X$ is geometrically integral. Equivalently apply irreducibility to the composite cover $X_K\to\mathbf P^2_k$ of degree $3[K:k]$. The three geometric points are now one $H$-orbit. Thus their sum maps to zero in $(Z_1)_H$ and hence in $(Z_1^0)_H$. If $P\in B_1$ has this divisor, its image $\bar P$ in $(B_1)_H$ lies in the image of $(R_1)_H$ by right exactness of coinvariants in (179). By the injectivity proved above it comes from a unique $\bar r$. The image of the cocycle representing $\alpha_X$ therefore equals $\delta\bar r$ in $(R_1)_H$. This proves vanishing there, and passage to any smaller finite field gives vanishing in its coinvariants as well. For $M$ finite choose $K$ also trivializing $M$ and factor through these coinvariants.

Consequently when the index is three and $v\in H^1(k,R_j)$ lifts $\alpha_X$, it has order $3^j$ by §189, whereas its image under **every** equivariant map to a module on which some open subgroup acts trivially has order at most $3^{j-1}$. Indeed $3^{j-1}v$ factors through the coefficient map $R_1\to R_j$ given by multiplication by $3^{j-1}$. The conclusion also holds on any prescribed finite list of such targets. This restriction concerns homomorphisms on the full $R_j$. It does not rule out a transfer defined only on a specific bounded-support submodule of §192.



## 194. A faithful-action requirement, via cyclic fixed fields

The result of §193 extends to any nontrivial closed normal subgroup $H$ of the absolute Galois group of a number field. Thus a linear target on the full $R_1$ detecting $\alpha_X$ must retain a faithful action of the full absolute Galois group. Here is the argument.

Replace $H$ by the intersection with the subgroup fixing a finite Galois splitting field for the surface and $\mu_3$. Such a subgroup still contains a nontrivial pro-three element $h$. Indeed choose a finite Galois field $L$ containing these data on which the original $H$ acts nontrivially. A generator in $L^\times$ of valuation one at a single prime above a completely split prime and zero at its other conjugates has independent conjugates modulo cubes. On adjoining their cube roots, an element acting nontrivially on $L$ permutes the Kummer coordinates nontrivially. Its commutator with a base element has nonzero image in the elementary abelian kernel. Lift through a pro-three Sylow of the subgroup of $H$ fixing $L$. Such $h$ has infinite order by the absence of odd torsion in absolute Galois groups. Replacing it by any nonzero power is harmless.

Suppose the image in $H^1(k,(R_1)_H)$ survives, so also on restriction to any extension of degree prime to three. For any smooth plane section $C$ defined over such an extension, the map of §191
$$
            J_C[3]\longrightarrow (R_1)_H
$$
is nonzero and is injective if $J_C[3]$ is irreducible there. Choose a power $h'$ of $h$ fixing this plane, a geometric point $O$ on it, and its $J_C[3]$. Write $F'=\bar k^{\langle h'\rangle}$. For every $P\in J_C(F')$ the Kummer vector of $P$ evaluated on $h'$ lies in the kernel of this map. Indeed represent $P$ by its difference of two $F'$-points $V$, choose a divisor $W$ representing a third of $P$, and choose $f$ of divisor $3W-V$. The residue representing the Kummer vector is $(h'-1)f$ in additive notation, so vanishes in $(B_1)_H$, and the coinvariant injection of §193 proves the assertion.

There is a smooth plane section of $j=0$ over an extension of degree prime to three. In an ordinary pencil the invariant $c_4$ is a section of $\mathcal O(4)$, nonzero at the twelve nodal fibres and therefore having a zero at some closed point of degree prime to three. Take $h'$ fixing also an isomorphism of its Jacobian with $y^2=1-4x^3$, and set $F=F'$. By Kummer theory $F^\times/T$ is cyclic of order three for $T=F^{\times3}$. If there is $b$ with $b,1-b$ in opposite nontrivial classes then $x^3=b(1-b),\,y=1-2b$ gives a point whose Kummer vector is nonzero modulo the kernel of $1-\zeta_3$. Indeed the function $(1-y)/2$ has divisor $3((0,1)-O)$ on the elliptic curve and leading coefficient a cube at infinity, so detects the Weil pairing with $(0,1)$ by the usual Kummer formula. The vector and its multiple by $1-\zeta_3$ span $J_C[3]$, contradicting nonzero image. Thus $T$ is rigid, meaning $1+x\in T\cup xT$ whenever $x\notin T$ is nonzero.

Here rigidity gives a nontrivial valuation with units in $T$. For clarity put $A=\{x\notin T:x\ne0,\,1+x\in T\}$ and $B=\{t\in T:tA\subset A\}$. Noncubes partition as $A$ and $A^{-1}$, and $-A=A$ since $(1+x)(1-x)=1-x^2$ forbids opposite choices for the two signs. Among three terms of pairwise distinct classes, the relation that the sum has the class of the second is transitive, since a cycle forbids every possible class of the triple sum and zero is impossible. Hence two elements of $A$ of the same class have product in $A$ by comparing $1,x,xy$. Opposite classes have product in $B$ by grouping with a third element of $A$ of the same class as one of them. If $t\notin B$ lies in $T$, then $tx\in A^{-1}$ for some $x\in A$, so $1/t=x/(tx)\in B$. Two elements of $A$ in distinct classes have sum in $A$ by comparing $(1+x)+y$ and $(1+y)+x$. For the same class their sum, if a noncube, also lies in $A$: if its class differs, compare $1+(x+y)$ with $(1+x)+y$, and if its class agrees use $(1+x)(1+y)\in T$ and the opposite class of $xy$. For $x\in A$ one has $1+x\in B$, since $(1+x)z$ with $z\in A$ in the same class is a sum of two elements of $A$ of opposite classes, while for opposite $z$ a failure would make $1/((1+x)z)$ a counterexample of the same class as $x$. Finally for $t\in B$ the sum $1+t$, if nonzero and in $T$, lies in $B$ by the sum rule on $z+tz$, while $1+t\in A^{-1}$ would express $1$ as a sum of two elements of $A$ and is impossible. Thus $A\cup B\cup\{0\}$ is multiplicatively closed, contains either $x$ or $x^{-1}$, and is stable under adding one, hence is a valuation ring as claimed.

Its valuation lies over some rational prime $p$ and has value group a subgroup of $\mathbf Q$ with bounded three-denominators, since all units are cubes and $F^\times/T$ is nonzero. This bound persists over finite extensions. But at that place one may take a smooth plane section $C'$ over an extension of the ground number field of degree prime to three, with $J_{C'}[3]$ irreducible there and $v(j)<0$. For locally soluble inputs simply approximate an ordinary tangent plane at a general local point and impose Hilbert irreducibility. In general first take a degree-four extension having a completion containing a point, by approximating a local cubic point field times a linear factor and imposing irreducibility elsewhere, and use the embedding at this completion. The generic mod-three action is irreducible since in an ordinary pencil all geometric generators are unipotent from the twelve nodes. An invariant line would give a nonzero three-torsion section. On the blown up rational elliptic surface three times its difference from the zero section is vertical, impossible since all fibres are irreducible and the square of the section difference is strictly negative.

For a further power of $h'$ fixing this new data, the first paragraph's Kummer test shows $J_{C'}(F'')$ is three-divisible over the corresponding finite extension $F''/F$. In particular it contains all three-power torsion. Over a finite local extension the elliptic curve is a Tate curve with parameter $q$ of positive valuation. The field generated by its $3^n$-torsion contains $q^{1/3^n}$ by the uniformization, since a Galois action fixing the corresponding torsion point must fix its representative by valuation. This contradicts the denominator bound: for every finite number subfield of $F''$ completion leaves its value group unchanged, and adjoining the fixed local extension increases its ramification index by a bounded factor. This proves the faithful-action requirement. It gives no termination bound on finite supports.
