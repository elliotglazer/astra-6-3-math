> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 5–83*

## 1. Two invariant directions on one horizontal cyclic group

Let the exterior involution invert a cyclic group $C$ of odd prime-power order and centralize an invariant $3$-group $D$ acting on $C$, with the tower a semidirect product. In the case $|C|=3^e$ the action factors through a cyclic quotient $D_0$. In particular in the commuting version, with two ramification exponents
\[
          d_j x d_j^{-1}=x^{1+3^{a_j}u_j},\qquad 3\nmid u_j ,
\]
one has only the action with the smaller exponent, together with a kernel. This follows either by the valuation of $(1+3)^{3^s}-1$ or directly from cyclicity of the principal units modulo $3^e$.

The parity assertion for either primitive orientation permits a point representation on which this whole kernel acts trivially. Indeed in the primitive coefficient field one can let $C$ act by its tautological character, $D_0$ by the corresponding field automorphisms, and $c$ by inversion of the roots, conjugating $\mathcal O$ simultaneously. This has multiplicity one at the indicated orientation and factors through the quotient. The direct sum over the two orientations has both required odd multiplicities. This argument remains valid with noncommuting $D$. It concerns what parity alone forces. It gives no vanishing claim about actual kernel-isotypic components. Independent anti directions, where parity also applies to products of the horizontal characters over the invariant field, escape this objection.

## 2. A distinction between two anti characters

Write $n=3^i\ge9$, $Q=3^a$, $x$ primitive of order $Qn$, $\sigma x=x^{1+Q}$, $t=x-1$. Add a central anti coordinate $z$ of order $Q$. Over the invariant field the pairs
\[
                    (x,1),\qquad (x,x^{n3^b})
\]
are among the characters to which the signed parity comparison applies when all old controls split and ramification is over good split pairs. Here $b$ is fixed and $a>b$ tends to infinity. Both pairs admit the same semilinear action of $h$ since $x^n$ is fixed.

Consider a good marker with inertia $h$, Frobenius $z$, and old Frobenius $1+\lambda^2B$ for integral invertible $B$. In the gauge of **e8-parity** §113 the two equations are
\[
 (\sigma-1)F_0=\lambda^2 B I_0,\qquad
 (\sigma-1)F_1=((1+\lambda^2B)x^{n3^b}-1)I_1 .
\]
For the first, all fixed residual digits have $P_n F_0=F_0$ and $P_n I_0=0$, where $P_n$ keeps the coefficient of $1$ in the basis $1,x,\ldots,x^{n-1}$ over the fixed field. In fact on a nonconstant component $\xi^j-1$, for $\xi=x^Q$, has $\lambda$-valuation at most one. For the second the right matrix has elementary valuations $n3^b$ in $t$ once $a$ is large. The left side has $t$-order at least $Q-1$ plus the order of $F_1$. Thus $I_1$ vanishes through all fixed residual digits under bounded normalization. In particular an ordinary simple pole of $F_1/W_1$ at a detecting marker would contrast with $F_0/W_0\in k((t^{n/3}))$ whenever $P_{n/3}W_0=W_0\ne0$.

There is a problem with comparing these cochains after restriction to the invariant field. At a fixed residual precision below $Q-1$, $h$ acts trivially in the gauge and the old inertia is trivial. For the first cochain the inertia upon restriction is
\[
                (1+\sigma+\cdots+\sigma^{n-1}) I_0=0
\]
at that precision. Its original ramified marker value is therefore compatible with the unramified comparison upstairs. The second cochain has the same property. A test that only eliminates ramified inertia upstairs cannot distinguish them. The observation is local, and does not assert equality of the two full global coefficient systems.

## 3. An alternative using a Heisenberg shift

Use notation different from **decision-product** §47. Let $h$ be invariant, $y,x$ anti, $x$ central, $[h,y]=x$. In the residual ring $R=k[[X,Y]]$ write $x=1+X,\ y=1+Y$, and
\[
              \sigma(x)=x,\qquad \sigma(y)=xy.
\]
The operator $H$ on a compact coefficient module is semilinear for $\sigma$. The exterior sign $c$ inverts $x,y$ and commutes with $H$. At the single old moving place the tower is unramified with Frobenius $h$. Over the invariant field all old controls must split and all new ramification must lie over split pairs. Under these assumptions and those of **e8-parity** §113, parity supplies both orientations for each primitive central character and arbitrary $y$ character of the same or lower order. In this case the $h$-orbit of one such pair already supplies all $y$ characters at that level. No assertion of a uniform integral basis follows.

### 3.1. A criterion for controlling the hidden branches

The next criterion supplements **decision-product** §57. Take a finite free $R$-module $M$ with $H,c$ as above. Assume there are $w,u\in M$ and a tensor $B\in M\otimes_R M$ such that
\[
          Hw=w,\qquad (H\otimes H-1) B=w\otimes u+u\otimes w .
\]
Assume $w$ is carried into its own line by $c$, and $w\ne0$ at $X=0$ over $L=k((Y))$. Put $N=M/Rw$ and write $N_L=N\otimes_R L$. Suppose the following checks hold.

1. Over $L$ the eigenvalues on $N_L$ have the form $1+\alpha Y+O(Y^2)$, with nonzero simple slopes $\alpha$ in a finite extension $k'$ of $k$. They belong to $k'[[Y]]$.
2. For every slope of this quotient, the eigenvalue of slope $-\alpha$ equals the inverse of that of slope $\alpha$. It suffices that all branches belong to a larger reciprocal family with the same simplicity of slopes.
3. If $v_\alpha,v_{-\alpha}$ are nonzero linear forms on $N_L$ over $k'((Y))$ satisfying $v_\alpha H=\mu_\alpha v_\alpha$, $v_{-\alpha} H=\mu_{-\alpha}v_{-\alpha}$, then $(v_\alpha\otimes v_{-\alpha})(B)\ne0$.

Then $w,u$ cannot both vanish on $H$-coinvariants at $X=Y=0$.

Indeed extend $c$ to fix $k'$. Since it sends $Y$ to $-Y/(1+Y)$, it sends a slope $\alpha$ to $-\alpha$ in this *same quotient*. Hence all reciprocal partners survive. The projection of $B$ to the tensor square of $N_L$ is invariant under $H\otimes H$, so in the indicated eigenbases its entries vanish away from the inverse pairs. The third assumption now gives nonsingularity. The conclusion follows by the determinant and splitting argument of **decision-product** §57. For completeness, the common divisor of the coordinates of $w$ is $\sigma$-stable up to units. Every such divisor is a power of $X$ up to units, by Weierstrass preparation in $Y$ and the infinite order of $1+X$ over $k((X))$. Thus $N$ is torsion free. On its free reflexive hull the determinant of the projected tensor is again invariant up to a unit and nonzero modulo $X$, hence a unit. Its image is contained in $N$, giving $N=N^{**}$ and primitivity of $w$. At the closed point write $u_0=(H-1)z$. Subtract $w_0\otimes z+z\otimes w_0$ from $B_0$. The resulting invariant tensor still induces an isomorphism $N_0^*\to N_0$. Contraction against forms annihilating $w_0$ gives an equivariant splitting of $M_0\to N_0$, so $w_0\notin (H-1)M_0$.

This is a criterion for an actual quotient of an ambient family. Merely having a nondegenerate tensor on the ambient family would not suffice. The linear slope check is used specifically to retain both members of each pair upon taking a quotient. The rank-three example of **decision-product** §58 has slopes beginning in even degree and $u_0$ nonzero on coinvariants.


### 3.2. A correction for alternating primary forms

Simple eigenvalues of the *first* pencil are generally unavailable. For example on a common primary space modulo scalar columns let $A=C_y$ and $D=C_h$ be alternating, with $D$ invertible. Then $\det(A+zD)$ is the square of its Pfaffian. If $\alpha$ is a simple root of the Pfaffian, the corresponding kernel has dimension two. In fact $D^{-1}A$ is self-adjoint for the symplectic form $D$. Generalized eigenspaces for distinct eigenvalues are orthogonal. The generalized eigenspace at $-\alpha$ has dimension two, and every self-adjoint operator on a two-dimensional symplectic space is scalar. The kernel at $\alpha$ therefore has nondegenerate restriction of $D$.

There is a replacement for checks 1–3 above. Use the odd parameter $z=(y-1)/(y+1)$, put $U=(H-1)/(H+1)$, and suppose the ambient family of possible nonzero eigenvalues of $U$ has the following properties over $L=k((z))$.

* The first terms are $\alpha z$, with opposite nonzero slopes in a finite extension of $k$. Each slope has two distinct branches over a splitting field. The union is stable under negation of $U$, and there are no repeated branches.
* At each slope its two branches are conjugate over $k(\alpha)((z))$. For example this follows if their second coefficients are the two roots of an irreducible separable quadratic over $k(\alpha)$ and the branches are power series over the corresponding quadratic extension.
* The dual eigenspaces of $N_L$ are at most one-dimensional at every branch, with no other eigenvalues or generalized blocks. On reciprocal pairs the projected tensor has nonzero contraction.

Then the conclusion of §3.1 still holds. The sign carries each slope to its opposite. Galois stability keeps both branches at that opposite slope, so it keeps the required negative eigenvalue of $U$, equivalently the inverse eigenvalue of $H$. This is enough for the tensor argument. The condition on branches is stronger than retaining both opposite slopes in the first-order pencil.

One sufficient linear algebra check for the last contraction can be phrased without selecting individual eigenvectors. Suppose the leading cochains of the two dual eigenvectors above $\alpha$ form a basis of $\ker(A+\alpha D)$, similarly at $-\alpha$, and the leading value of the tensor between these bases is the pairing $D$ with the second input conjugated by the exterior sign. Here the sign preserves $A$ and negates $D$, so it identifies the opposite kernel with the original one. By the preceding symplectic calculation this leading matrix is nonsingular. The exact tensor has only inverse entries, so these entries are nonzero. This is conditional on the cochain comparison, including the absence of scalar or inflated leading vectors in the chosen normalization.

### 3.3. Two local difficulties

A slot with tower inertia $y$ and Frobenius $x$ has strong local control in a free residual $R$-module. At a good place with trivial residual action the relation $Y F=X I$ gives $F=X p,\ I=Y p$ by coprimality. Thus both readings vanish at the origin. This would allow two independent old tests of the moving slot if the tests pair nontrivially at this additional slot. But when $X=Y=0$ the local equation places no bound on the length in $H-1$ of $p$, or even of $I,F$ before obtaining a free lattice. A primary bound with the pure conditions at the other slots does not itself establish the finite $R$-module hypothesis.

In the other direction, replacing the inertia by $y^a h^b$ with $b$ a unit gives a bound on the $H$-length of the Frobenius row at the origin. However mod $X$ the Frobenius can now occupy the eigenvalue $H=y^{-a/b}$, because $(y^a H^b-1)F=0$ there. On this eigenspace the ordinary pure Frobenius condition cannot be imposed without proof. An argument using the primary pencil computed with this condition to exclude the eigenspace would be circular.
