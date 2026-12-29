> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# A finite reciprocal-twist obstruction with arbitrary tame support

26 December 2026. Draft extending [the tower calculation](xu-tower.md). No density or finiteness hypothesis enters this test of a given pair. It cannot by itself decide a cubic surface.

Let $m>0$ be cube-free, prime to $3$, with $m\not\equiv\pm1\bmod9$. Set $m^\vee=\operatorname{rad}(m)^3/m$. Use
$$
 E_t:\ y(y+t)=x^3,\quad k=\mathbf Q(\zeta_3),\quad \theta=\zeta_3-\zeta_3^2,\quad
 S_j(t)=\operatorname{Sel}^{\theta^j}(E_t/k),\quad
 W_j(t)=\operatorname{im}(S_j(t)\longrightarrow S_1(t)).
$$
In first-kernel coordinates with generator $(0,0)$, the two first spaces are the same space $V$ of characters $G_k\to\mathbf F_3$. Signs refer to conjugation of the argument by complex conjugation. Let $\lambda$ be the place above three and $V^-_0$ the kernel of localization at $\lambda$ on $V^-$.

With $x=\chi_m$ the cube-root character relative to $\zeta_3$, write $u|_w=c_w(u)x|_w$ at each $w\mid m$. Write $\delta=(\psi-\bar\psi)/\theta^3\bmod\theta$, using the CM character $\psi$ of $E_1$. One may replace $\delta$ by $\chi_3$ in the test. Identify $1\in\mathbf F_3$ with $\zeta_3$ and read invariants in $\mathbf F_3$. Let $b$ be the rank of
$$
 B(u,v)=\sum_{w\mid m}c_w(u)\operatorname{inv}_w(\delta\cup v)
 \quad (u\in V^-_0,\ v\in V^+).
 \tag{1}
$$
**Claim.** The two codimensions of $W_3$ in $V$ sum to at least $2b$. In particular
$$
 \boxed{\operatorname{rank}E_m(\mathbf Q)+\operatorname{rank}E_{m^\vee}(\mathbf Q)
 \ \le\ 2(\dim V-1-b).} \tag{2}
$$

## Local comparison and finite construction

Use [the tower calculation, §§2–4](xu-tower.md), adapting [Xu, §5](https://arxiv.org/html/2612.32072v1#S5). The following details explain the scope.

Transport compatible CM bases by $(X,Y)\mapsto((\sqrt[3]t)^2X,tY)$. The characters on the target and on the coefficient conjugate of the source are
$$
 \rho=\psi\zeta_3^{2x},\qquad \rho'=\bar\psi\zeta_3^{2x}.
$$
The base curve has all of its 3-torsion over $k$. Thus $\psi\equiv1\bmod\theta^2$. The odd character $\delta$ is unramified off three, hence a multiple of $\chi_3$, nonzero by the Frobenius roots $(-1\pm3\theta)/2$ at seven. The characters $\rho,\rho'$ agree through level three. Their torsion point cocycles $\kappa=(\rho-1)/\theta$ and $\kappa'=(\rho'-1)/\theta$ satisfy
$$
 \kappa\bmod\theta=\kappa'\bmod\theta=x,\qquad
 \kappa-\kappa'=\theta^2\delta\bmod\theta^3.
 \tag{3}
$$
The conjugated source torsion cocycle is $-\kappa'$, giving the same span. At every $w\mid m$ the first quotient has order three. The torsion point generates by the valuation of $m$ in the descent function $y$. Iterating, all local point cocycles at every level are multiples of the respective torsion cocycle, including coboundaries. This works at inert places too. Away from $3m$ the local conditions are unramified.

At $\lambda$ the first image is $U_2/U_4$, where $U_i=1+\lambda^i\mathcal O_{k_\lambda}$ in Kummer coordinates. The torsion value gives depth two up to sign by the hypothesis modulo 9. Substituting a uniformizer as first coordinate on the curve gives depth three after division of $y$ by $-t$. Together these give the full order-nine image. The rational unit line is the negative line in character coordinates, so $x$ spans the local negative image. Globally $x$ belongs to every $W_j$ up to a nonzero multiplier.

The two level-two conditions agree everywhere. At $\lambda$ the two Weil pairings agree up to scalar in the identification of two-dimensional $\mathbf F_3$-modules. The point images are self-annihilating for the same symmetric Tate form. They project onto the same first image and both intersect the isotropic kernel of projection in the inclusion of that first image. They share a vector projecting to the nonzero torsion class by (3). Lift a complementary first generator to $z,z'$ in the respective images. The difference lies in the isotropic kernel. Expanding the self-pairing of $z'$ shows the difference is orthogonal to $z$, and it also pairs trivially with the common vectors. Self-annihilation proves equality. The other places follow from (3) and good reduction. In particular $W=W_2(m)=W_2(m^\vee)$.

Compute $V$ by taking cube classes of $\zeta_3$, a generator of $\lambda$ and generators of the prime ideals over $m$ in the principal ring $\mathbf Z[\zeta_3]$. Impose local membership by valuations, residue tests away from three and the unit filtration at three. Conjugation on the radical includes a sign reversal when converted to a character. In (1) the unramified character $\delta$ is read up to common scaling by the cubic symbol of 3, and the other character by its tame inertia.

## Comparing lifts with the same first character

Take $u\in V^-_0\cap W_3(m)\cap W_3(m^\vee)$. Choose Selmer cocycles $G,F$ of level three lifting $u$, on the target and on the coefficient conjugate of the source. As the actions agree at level three and the first reductions are identical as cocycles,
$$
                 Z=(G-F)/\theta
$$
is a global level-two cocycle on the target. Its localization is Kummer at $\lambda$. Indeed both cocycles there have zero first reduction, so dividing each by $\theta$ gives a level-two point class on its own curve, by the preimage property of the Kummer sequence. Then use the level-two comparison. At all good places away from three the quotient is unramified.

At $w\mid m$ write $G=\nu\kappa,\ F=\mu\kappa'$ locally. Then $\mu\equiv\nu\equiv c_w(u)\bmod\theta$. By (3)
$$
             Z=\frac{\nu-\mu}{\theta}\kappa+\theta\,c_w(u)\delta
                    \quad\bmod\theta^2.
$$
Take $v\in W^+$ and a global level-two Selmer lift on the target. Pair the lift with $Z$ by the Weil pairing and sum local invariants. All point terms pair to zero. In the remaining terms the pairing with the included first kernel reads the projection of the other argument to the first kernel, up to one fixed nonzero factor. Indeed in the basis $1,\theta$ the Weil pairing is a nonzero alternating form. Global reciprocity thus proves
$$
 B(u,v)=0\qquad (u\in V^-_0\cap W_3(m)\cap W_3(m^\vee),\ v\in W^+). \tag{4}
$$
No identification of the first two lifts beyond level one was required.

## Accounting for ranks without assuming finiteness

For each curve over $k$ let $N$ be its three-primary Tate–Shafarevich group. Write $I$ for the first point image. The Kummer sequence gives
$$
 W_j/I \simeq N[\theta]\cap\theta^{j-1}N.
$$
Only the finite quotient $M$ of $N$ by its maximal divisible subgroup contributes to successive losses. In fact the divisible subgroup is $\theta$-divisible by $\theta^2=-3$ and splits off as a module over the local Eisenstein DVR. One can also project onto the corresponding intersections in the quotient by lifting a preimage and subtracting a divisible element. The same divisible first kernel cancels at successive levels. Finiteness of $N[\theta]$ gives finiteness of $M$.

In particular the losses $W_2/W_3$ in the two signs have equal dimensions. To see it take
$$
 D=M[\theta^2]\big/(M[\theta]+\theta M[\theta^3]).
$$
Multiplication by $\theta$ identifies this with the quotient of the successive intersections above, reversing signs. With the perfect Cassels–Tate pairing on $M$, the form $(a,b')\mapsto\langle\theta a,b'\rangle$ on $M[\theta^2]$ is symmetric because the adjoint of $\theta$ is $-\theta$. Its radical is the denominator defining $D$. Indeed $\theta a$ must belong to $M[\theta^2]^\perp=\theta^2 M$. Writing $\theta a=\theta^2 z$ gives $\theta^3 z=0$ and $a-\theta z\in M[\theta]$, and the reverse inclusion follows immediately. The resulting perfect form on $D$ changes sign under simultaneous complex conjugation, so its two sign spaces are perfectly paired. This proves the equality of losses.

Let $a=\operatorname{codim}_V W$ and let $h_t$ be the loss in the negative sign from $W$ to $W_3(t)$. Restricting (1) to $(V^-_0\cap W^-)\times W^+$ reduces its rank by at most $a$, by the sum of the two codimensions. By (4) the remaining rank is at most $h_m+h_{m^\vee}$. Hence
$$
 \sum_{t=m,m^\vee}\operatorname{codim}_V W_3(t)=2a+2h_m+2h_{m^\vee}\ge2b.
$$
The first point image over $k$ has dimension $1+\operatorname{rank} E_t(\mathbf Q)$. The torsion gives one dimension and the two rational sign components of the free part have equal rank because $\theta$ interchanges them up to isogeny. This yields (2).

## A whole-support consequence

Suppose all $d$ prime divisors $p_i$ of $m$ split in $k$ and are pairwise cubes at one another. Then $V^-$ has basis $\chi_{p_i}$ and $V^+$ has basis the restrictions of cubic Dirichlet characters of the respective prime conductors. The latter are unramified at three, hence in the first local image (the unramified cubic Kummer line has depth three). At their own primes the Dirichlet characters kill the rational uniformizer and hence lie on the required line by local reciprocity. At each other prime they vanish. Together the two families attain the upper bound $2d$ from valuations after the wild condition, as $\zeta_3,\lambda$ complement the allowed local unit space.

Let $I_*$ be the indices for which 3 is a noncube modulo $p_i$. In the indicated bases (1) is a diagonal pairing, restricted in the first variable to $\sum_i e_i\ell(p_i)=0$, where $\ell$ is the unit logarithm modulo 9 with $\ell(4)=1,\ell(-1)=0$. Before restriction precisely the entries in $I_*$ are nonzero. Indeed the local invariant there pairs a nonzero unramified character with a ramified one, and the two conjugate contributions are equal by parity and the inversion of $\zeta_3$. Consequently
$$
 b=|I_*|-\mathbf 1_{\{i:\ell(p_i)\ne0\}\subseteq I_*}.
$$
The set on the left of the containment is nonempty by the hypothesis on $m$. Thus one obtains an input test at arbitrary support size. No exceptional primes need to be searched for to evaluate the test. At two primes, if one is $1\bmod9$ with 3 a noncube there, the other $4$ or $7\bmod9$, and both are cubes at each other, $b=1$. The third-level loss forces one rational rank at most one by [the tower note, §10](xu-tower.md).

A zero pairing gives no assertion of simultaneous success. Even when (2) is strong, bounding a sum of ranks need not identify which twist has which rational class. The test does not bound the number of twists that must be tried for a given surface.

## Other inputs, including wild support

For any cube-free $m>1$ keep (1) with only the places $w\mid m$ away from three. Now use as domains $A,C$ the negative and positive characters unramified off $3m$, obeying the tame first lines and vanishing at $\lambda$. These are subspaces of both first spaces $V_t$. Write $b_0$ for this restricted rank. The analogue of (2) is
$$
 \operatorname{rank}E_m(\mathbf Q)+\operatorname{rank}E_{m^\vee}(\mathbf Q)
 \ \le\ \dim V_m+\dim V_{m^\vee}-2-2b_0+2\,\mathbf1_{3\mid m}.
 \tag{5}
$$
The first spaces can still be computed by the same tame tests and the following local descriptions. Use the sign in character coordinates.

* For $m\equiv\pm1\bmod9$ both twists are local cubes. The first space of $E_1$ at $\lambda$ has generators $[\zeta_3]$ from the point $(-1,\zeta_3)$, and a depth-three class from the uniformizer calculation. It is common to both curves.
* For $3\mid m$ order the twists $t_1,t_2$ with $v_3(t_i)=i$. Write $U_i'$ for their local first images. Each has dimension two, as the local order of the first kernel is three and $|\theta|_{k_\lambda}=1/3$. The line of $x$ is negative in both. In $U'_1$ the solution $y$ near $1$ to $y(y+t_1)=1$ satisfies $y\equiv1-t_1/2\bmod9$, so gives a rational unit noncube independent of the torsion valuation. Thus $U'_1$ is the whole negative local space. In $U'_2$ take the first coordinate $\pi^2$ for a uniformizer $\pi$ at $\lambda$. The solution with $y/\pi^3$ near 1 of $(y/\pi^3)(y/\pi^3+t_2/\pi^3)=1$ has exact depth one after division by $\pi^3$, by Hensel. Its class is independent of the torsion class by valuation. Taking $\pi=\theta$, $t_2=9d'$, the unit $s=y/\theta^3$ solves $s(s+\theta d')=1$ near one. Its conjugate is $s+\theta d'=s^{-1}$ by Hensel uniqueness, so its character is positive. Hence $U'_2$ has one dimension of each sign. This is also a finite determination, by lifting modulo the fourth unit group.

For $D=A,C$, let $D_i=D\cap W_2(t_i)$, with either ordering if $3\nmid m$. A level-two lift of a class in $D$ divides at $\lambda$ by $\theta$ to a first point cocycle. When moving between the curves all other local conditions agree. Thus if the two wild first spaces agree the two $D_i$ agree, without needing equality of the full level-two local conditions.

In the wild-support case
$$
 A_1\subseteq A_2,\qquad C_2\subseteq C_1,\qquad
 \dim(A_2/A_1),\ \dim(C_1/C_2)\le1 .
$$
Choose lifts in the appropriate sign by averaging. In natural cohomological signs at the second level a lift of a negative first character has positive sign, and conversely, since conjugation negates $\theta$. Thus the divided local character for $A$ has positive sign modulo the torsion line, and for $C$ it has negative sign modulo that line. This follows by the first-kernel inclusion, whose kernel on local cohomology is exactly the torsion line by the connecting sequence. The local action on cohomology is independent of the lift of local conjugation. Coefficient conjugation for source transport changes the divided character at most by sign at this level. Because $(U'_1)^+=0$ and $(U'_2)^-\subset (U'_1)^-$, the inclusions follow. For the reverse directions choose linear sections of the lift maps in the indicated signs. The failure of local membership is measured by at most one coordinate in the divided character modulo $U'_1\cap U'_2$. Its kernel is contained in the smaller subspace, proving the bounds.

Take $t_2$ as target. For $u\in A\cap W_3(t_1)\cap W_3(t_2)$ choose lifts whose reductions at level two have the natural positive sign. At $\lambda$ the first projection of $Z$ belongs to the target first local image. Indeed it is the difference of the two divided level-two restrictions. In the unequal case the source contribution lies on the common torsion line. For $v\in C_2$ the local testing lift is the inclusion of a first point character. Its pairing with $Z$ is therefore zero by first-level self-orthogonality, which follows from local Tate duality for the self-dual isogeny $\theta$ up to a unit. This proves (4) with $A,C_2$ in place of $V^-_0,W^+$ and the sum away from three.

Let $a_i,c_i$ be the codimensions of $A_i,C_i$ in $A,C$ respectively. Then $a_i+c_i\le\operatorname{codim}_{V_{t_i}}W_2(t_i)$. The rank inequality reads
$$
 b_0\le a_1+c_2+h_{t_1}+h_{t_2},
$$
by first restricting to $A_1\times C_2$, then intersecting $A_1$ with the two third spaces.

For clarity let $d_i^\pm$ denote the losses from $V_{t_i}^\pm$ to $W_2(t_i)^\pm$. Each is even. The alternating Cassels–Tate pairing on $M[\theta]$ has radical $M[\theta]\cap\theta M$ by adjointness. Its nondegenerate quotient is the first loss, and conjugation preserves the form, giving nondegenerate alternating restrictions on the two signs separately. This also sharpens the minimum-rank consequence of (2) to $\min_t\operatorname{rank}E_t(\mathbf Q)\le\dim V-1-2\lceil b/2\rceil$.

If $3\nmid m$ then $a_1=a_2,c_1=c_2$. If $3\mid m$ then $d_2^-=a_2$ since $V_{t_2}^-=A\oplus\langle x\rangle$ with $x$ persistent, and $d_1^+=c_1$ since $V_{t_1}^+=C$. Hence $d_1^-+d_2^-\ge2a_1$. Indeed if $a_1=a_2+1$ then $a_1$ is odd, so $d_1^-\ge a_1+1$. The identical parity argument gives $d_1^++d_2^+\ge2c_2$. Thus in either case the aggregate level-two loss is at least $2(a_1+c_2)$. Adding the equal-sign third losses proves (5).

## Computing (2) with rational residues only

For the original range in (2), factor $m=\prod_{j=1}^d p_j^{e_j}$ and let $S$ consist of the indices with $p_i\equiv1\bmod3$. Choose either nonzero ordinary additive cubic character $\gamma_i$ of conductor $p_i$ for each such index. Define a matrix over $\mathbf F_3$ by
$$
 R_{ij}=\gamma_i(p_j)\quad(j\ne i),\qquad R_{ii}=-e_i^{-1}\sum_{j\ne i}e_jR_{ij}.
$$
Write $l_j=\ell(p_j)$. In these coordinates
$$
 V^-=\ker R,\quad V^-_0=\ker R\cap\ker l^t,\quad V^+=\ker R^t,\quad
 B(t,f)\doteq\sum_{i\in S}t_i e_i^{-1}\gamma_i(3) f_i,
 \tag{6}
$$
where $\doteq$ permits a common nonzero multiplier.

Odd characters have rational radicals by restriction and norm, so they are $\chi_{\prod p_j^{t_j}}$ using the valuation condition at three. At a split prime remove the valuation by subtracting $t_i e_i^{-1}x$ and test the remaining residue, giving $R t=0$. At an inert prime rational units are cubes locally. The wild restriction is zero precisely when $l^t t=0$.

Even characters extend to ordinary cubic characters of $\mathbf Q$ by prime-to-three restriction and transfer. At three the even first line is unramified, excluding a conductor-nine part. Thus these characters are $\sum f_i\gamma_i$. At a split prime $p_j$ membership in the local line is equivalent to evaluation zero on $m$. The unramified terms give $e_j\sum_{i\ne j}f_i\gamma_i(p_j)$ and the ramified term is $-f_j\sum_{i\ne j}e_i\gamma_j(p_i)$. At an inert prime the unramified reading must vanish, giving the corresponding column with the harmless residue-degree multiplier two. These are the equations $R^t f=0$. Finally local reciprocity against the unit 3 at split primes gives the last formula in (6) up to common scaling.

For (5) the same computation works with the following changes. Use only prime factors away from three in $R,l$, and put $g_i=\gamma_i(3)$. Write $[R^t\mid l]$ for augmentation by one column, representing the extra ordinary character $\ell$ of conductor nine.

* If $3\nmid m$ and $m\equiv\pm1\bmod9$, then $A=\ker R\cap l^\perp$, $C=\ker R^t\cap g^\perp$, $V^-_t=A$ and $V^+_t=\ker[R^t\mid l]$. Indeed the entire local first image at three has positive sign, and zero localization requires that both the ramified and unramified readings vanish.
* If $3\mid m$, use $t_1$ to fix the exponents $e_j$ and replace the diagonal by $-e_i^{-1}(g_i+\sum_{j\ne i}e_jR_{ij})$. Then $A=\ker R\cap l^\perp$ and $C=\ker R^t$, since $g=-R e$. Moreover
$$
 V_{t_1}^-=\langle x\rangle\oplus\ker R,\quad V_{t_2}^-=\langle x\rangle\oplus A,\quad
 V_{t_1}^+=C,\quad V_{t_2}^+=\ker[R^t\mid l].
$$
Here subtract the persistent class to eliminate the valuation at three on the negative side. On the positive side the first curve requires zero localization at three. On the second curve the required line is exactly the annihilator of $x|_\lambda$ in the positive local space. This follows from first-level self-orthogonality and the perfect Hilbert pairing between the two signs. Evaluation on $x$ at three vanishes automatically by reciprocity and the tame conditions. Even global characters ramified at three are exhausted by allowing $\ell$.

In both cases the diagonal in (6) on $A\times C$ gives $b_0$. The reference implementation (earlier note `reciprocal_test.py`) uses elementary trial division and linear algebra. Its running time is deliberately unoptimized. A supplied exact integer always gives a finite calculation irrespective of the outcome.

The all-support comparison is a proposed adaptation, checked in a second agent's reading. The other local cases and the rational formula incorporate that reader's suggestions. No formal verification or priority claim is intended.
