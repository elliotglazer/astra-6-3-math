> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 3222–3281*

## 58. The exact first subgroup on the flex curve

There is a second marked class on a fixed curve of the pencil, in addition to the obstruction on the eight-label Prym. The flex curve maps directly to $X$.

Keep $\mu_3\subset k$, the general axis and twelve nodals, with notation from [conductor_three.md, §20](conductor_three.md). Use $p:C_f\to B$ for the smooth projective flex cover, $i:C_f\to S$ for its map to the blown-up pencil surface, $D^+$ for the curve of order-three subgroups and $L^+$ for the curve additionally choosing a coset of the subgroup in the affine flex plane. Use $D,L$ also for the smooth curves of the corresponding fields in §50, so $L\to L^+$ forgets the orientation of $P_*$. Put $R=F^\perp/\mathbf ZF$ and let $u\in R/3$ be represented by $H-3O$ with $O$ any of the three exceptional sections. Use geometric intersection throughout.

The correspondence sending a flex to the four cosets through it gives an isogeny
\[
            C_+:J_f=\operatorname{Jac}C_f\longrightarrow
                           (\ker N_{L^+/D^+})^0 .
\]
There is a Galois-equivariant equality
\[
           \boxed{\quad j_f:u^\perp\xrightarrow{\;\sim\;}\ker C_+,
                 \qquad 2[\operatorname{Pic}^1 C_f]=j_{f*}\eta
                                \text{ in }H^1(k,J_f),\quad}        \tag{A88}
\]
where $\eta_g=gO-O$ as in (53) of that note, with the same choice of torsor sign. Here $u^\perp$ includes the line $\langle u\rangle$. Also $j_f(u)$ is, up to sign, the character of the unramified cyclic cover by lines of the **ordinary** cyclic surfaces $f=h^3$.

### 58.1. Incidence and order

The geometric group on the nine flexes is the full affine group with linear part $\mathrm{SL}_2(3)$ by §48.3. At a node the cycle type is $1^3\,3^2$. Thus $g(C_f)=16$. The threefold choice of a coset over $D^+$ is étale. A nodal transvection fixing the direction has a fixed flex, so acts trivially on the parallel classes, and at a node moving the direction its cube acts trivially. The geometric group is $S_3$, since the direction stabilizer induces both translations and negation on the quotient. Thus $g(L^+)=25$ and pullback $J_{D^+}\to J_{L^+}$ is injective. Any nonzero element of its kernel would cut out a cyclic cubic subcover.

The matrix $C_+^\dagger C_+$ using the transpose correspondence counts four classes through a given point and one through any distinct pair. Thus it gives $[3]$ on $J_f$, since the all-ones correspondence factors through $B$. The same factorization gives zero after composing $C_+$ with norm to $D^+$. One may move degree-zero divisors off the finitely many singular parameters. The connected norm kernel has dimension $25-9=16$, so it is the image. Its induced polarization has degree $3^{18}$: its orthogonal complement is the injected $J_{D^+}$, with induced polarization three times the principal one. Their intersection is the kernel of either restriction of the ambient principal polarization, by duality of inclusions and quotient maps. Comparing pullback to $J_f$ with its triple principal polarization gives
\[
                            \#\ker C_+=3^{16-9}=3^7.
\]

### 58.2. Restrictions on the flex curve

For $v\in u^\perp$ choose a lift $V\in\operatorname{Pic}\bar S$ with $F\cdot V=H\cdot V=0$. This is possible by adding a multiple of $F$. Put $j_f(v)=i^*V$. More generally, whenever $F\cdot V=0$,
\[
               3i^*V=p^*\mathcal O_B(H\cdot V),\qquad
               C_+ i^*V=p_{L^+}^*\mathcal O_B(H\cdot V)             \tag{A89}
\]
as divisor classes, using also the divisor correspondence in nonzero degree. For the first equality take the graph of the tautological flex on the base-changed surface. Three times that graph is linearly equivalent on the generic fibre to $H$. For the second use the degree-three divisor of the flexes of one coset, also equivalent to $H$. Intersect these equalities with the pullback of $V$ and push to the indicated base curve. Every vertical discrepancy pairs trivially: each vertical component maps either to a point or onto a whole integral fibre on $S$, and $V\cdot F=0$. One may use a resolution, with the same intersection test on exceptional curves. Projection formula on the graph or finite coset incidence gives precisely the stated left sides. Changing $V$ to $V+3V'+mF$ preserving both degrees has $H\cdot V'+m=0$, so (A89) gives independence of the lift. It also puts the image in $\ker C_+$.

A class in the kernel of $j_f$ must be a multiple of $u$. On the cover of pairs $(P,T)$ consisting of a flex and a nonzero three-torsion point, the difference of the pullbacks under $P+T$ and $P$ of $i^*V$ equals the pullback of $j(v)$ of (51) in [conductor_three.md](conductor_three.md), up to sign. Indeed $[P+T]-[P]$ is generically the same class as $[O+T]-[O]$ and vertical discrepancies disappear in pairing with $V$ as in (A89). The latter pairing equals $j(v)$ by the translation calculation of §20.3 there. More explicitly a function of divisor $3([O+T]-[O])$ on the generic fibre has identical vertical corrections on any two sections pulled from $S$, since they meet the same components. Their evaluation ratio has cube-root character $e_3(\partial_3 v,T)$ for their difference $v$, by the Weil-pairing identity. One may use a difference of sections avoiding the generic support. Vertical multiples of $F$ in $V$ have zero pairing with the degree-zero divisor.

Over $D$ the pair cover has group $\mathbf F_3^2\rtimes C_3$ acting on the affine plane, with point stabilizer a linear transvection subgroup. Characters trivial on this stabilizer factor through the one quotient by the direction $\langle T\rangle$, giving precisely $L/D$. That character is $j(u)$ since $P-O$ is a three-division point of $H-3O$ and pairing its Kummer differences with $T$ gives the coset quotient. Thus the only geometric three-torsion on $D$ killed by this pullback is the line of $j(u)$. Now use injectivity in (52) of [conductor_three.md](conductor_three.md).

### 58.3. The last line is nonzero

Take $d:C_f\to R_{\rm ax}$ sending a flex to the intersection of its tangent with the axis. The axis is not a flex tangent since it cuts $X$ transversely. Even at a singular limiting flex the limiting tangent cuts out the triple limiting point on the integral cubic by specialization, so cannot pass through an axis point of $X$. We have
\[
                     d^*[p_i]=3i^*O_i .
\]
Indeed near any flex specializing to $p_i$ the tangent family intersects the plane cubic in the triple graph of the flex. Evaluating at the axis gives order three times that of coincidence of the two sections of the tangent family. Coincidence is cut out by the axis equation on the tangent line, hence by $i^*O_i$ on the blown-up pencil. The other two factors of the binary cubic are units there. Each $i^*O_i$ has degree two. The relative Hessian has class $3H+2F$ on $S$: the bundle of vector planes is $\mathcal O^2\oplus\mathcal O(-1)$ and the Hessian determinant has the extra square of its dual determinant. No nodal cubic is contained in its Hessian. The exceptional sections avoid the nodes and are not contained in the flex curve for a general axis, since through an ordinary nonparabolic point only two tangent directions have triple contact. The intersection degree also follows by projection formula since the horizontal Hessian divisor is generically reduced and its normalization is $C_f$.

Consequently the ordinary lift of the tangent to a line on $f=h^3$ is the cube root of the binary cubic of the axis evaluated at $d$. Its unramified character on $C_f$ is, up to sign,
\[
                   i^*(O_1+O_2+O_3-3O)=j_f(u).
\]
This cover is connected. On the lifts of two distinct flex tangents the incidence relation is a perfect matching: their intersection in the plane is off the cubic, with three distinct lifts. An incidence permutation commuting with the deck and fixing the nine flex labels must act on each triple by a common shift, by these matchings. Two independent translations in the affine plane of flexes lift to automorphisms with nontrivial central commutator on the surface. In Hesse coordinates they are diagonal $(1,\zeta,\zeta^2)$ and cyclic permutation, whose commutator is a nontrivial scalar on the three plane coordinates and identity on the fourth. One may first rescale the three coefficients of (A68) to one. These two transformations commute projectively, each preserves the cubic, and neither has fixed points on a smooth generic Hesse member, so they are translations. Any monodromy lifts of the same translations differ from these by central shifts. Thus their commutator gives the full deck group. This proves transitivity and hence $j_f(u)\ne0$. Together with the order computation this proves the first equality of (A88).

Finally $i^*O$ has degree two and its conjugate differences give exactly $j_f(gO-O)$. This proves the second equality. The class of $\operatorname{Pic}^1 C_f$ is killed by three since $\deg i^*H=15$ and $\deg p=9$. Thus it vanishes if the mark in (A88) is genuine for $C_+$ as an isogeny onto its image. This suffices for a point: a rational divisor class of degree one on $C_f$ has Euler characteristic $1+1-16=-14$, prime to three. Its line-bundle obstruction is killed by nine and by this Euler characteristic, by the determinant argument of §54. Push an actual divisor to $X$ and apply prime-to-three descent.

There is also a degree-eight rational class on $L^+$, given by $C_+i^*O$. Its independence of the chosen $O_i$ follows from (A89). Its Euler characteristic is $8+1-25=-16$, so the same argument removes its three-primary line-bundle obstruction. In particular $L^+$ and $L$ have index prime to three. This alone has no point implication for $X$: they label triples of flexes.
