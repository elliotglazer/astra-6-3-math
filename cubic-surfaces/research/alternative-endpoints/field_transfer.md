> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 1438–1563*

## 35. Two orientations above one prime and four actual independent classes

Use §31 and §34, with no geometric Eckardt point. The specialization inputs in [exchange_deep.md, §§23–26](exchange_deep.md) can be taken with one additional completely split tame prime at a transverse pair of tritangent planes. We specify the local conditions needed here. Keep the nonsquare auxiliary orientation by Hilbert irreducibility and take the final quadratic extension for that orientation. Write $k$ for the field after this extension. At the selected place of the field **before** this last extension impose the following conditions.

* The prime has good reduction for $J_1$, splits its whole $J_1[3]$, and the marked triple is split.
* Approach a transverse tritangent pair in local scalar frames with $v(A)=1$, $v(B)=2$, and $C=(AB)^{-1}$ a noncube after removing the cube of a uniformizer.
* The place is in the good open for the frames $T_i,Z$ of §34 and $v_0$ is a unit there.

The last condition holds at the transverse pair since $v_0=0$ there would give a concurrent tritangent in $L=0$. The first condition is a further fixed splitting condition. For the second, $A,B$ are transverse parameters, so the unit classes can be prescribed independently. These conditions are open once the prime is chosen. One can impose them in the centre specialization of the other note by perturbing the marked point on the line into the étale open, then taking the prescribed roots close to the resulting centre at this prime. The splitting prime has trivial terms in the ray tests. The all-branch local checks and the incidence argument are those of the split-prime construction in that note.

### Which character appears at this prime

The full $S_3$ assertion matters here. Before the orientation extension the action on the lines of the smooth central cubic is determined by the grid permutations and the resolvent permutations. Indeed the other eighteen lines are indexed by one root and one bijection between the two triples, as in §26.5 of the other note. An element fixing the roots therefore commutes on all lines with every element fixing the grid pointwise. The latter subgroup acts by all of $S_3$ on the perpendicular lattice by §34. The former acts there inside the order-six discriminant kernel because the grid shifts have order dividing three. The centre of this order-six group is trivial. It follows that the perpendicular action is exactly the resolvent action up to an isomorphism of the two copies of $S_3$. In particular no extra factor involving $d$ or $\rho$ occurs in its cyclic character.

In (51) of the other note take $U=1$ and put $H=u_0+v_0 V$. After multiplying by $A$ the local polynomial becomes
$$
                        1-H^3/\rho+A G(H)
$$
with $G$ integral and $\rho=B/A$ of valuation one. On substituting $H=\sqrt[3]\rho\,Y$ the three residual roots are simple. All roots thus lie in the cyclic $\rho$ field and have $H$-valuation $1/3$. This proves that the local perpendicular field is precisely that cubic field. The quadratic orientation extension splits here. At its two places the two restrictions of $\theta$ are $\rho$ and $-\rho$ in additive notation, since an odd permutation conjugates a rotation to its inverse. The other characters and the original classes $u,v$ are unchanged. Name the places $+$ and $-$ in that order.

### Transverse local first Kummers

Over the common local field write $\chi_s$ for the Kummer character of a scalar $s$. For $s=A,B,C$ the local point space is exactly
$$
                              K_{s,\mathrm{loc}}=\chi_s M .
$$
Indeed the original three-torsion is split, so for $m\in M$ the Kummer of $m$ on the twist is $\chi_s m$, using a division in $J_1[3]$. This gives five independent classes since $\chi_s\ne0$, and the local quotient has dimension five by invertibility on the open pro-residue-characteristic group. The characters $\chi_A,\chi_B$ are independent since $\chi_C$ is nonzero unramified and $\chi_\rho$ is ramified. The three local spaces are pairwise transverse.

The classes $u,v$ have local values
$$
                       u_*=\chi_A m_1,\qquad v_*=\chi_B m_2
$$
with $m_1,m_2$ independent in $M$. In the good frame after adjoining the scalar roots the two point representatives reduce to signed differences of the lines of the two distinct tritangent planes. These vectors are independent by §24.2 of the other note. A point reducing to such a vector has the Kummer of that vector, since after subtracting it the formal group has unique $\lambda$-division and the division descends. Also $\eta$ vanishes here by line splitting. The plane spanned by $u_*,v_*$ meets $\chi_C M$ only in zero by independence of $m_1,m_2$ and $\chi_C=-\chi_A-\chi_B$.

Take **any** actual decomposition of (49),
$$
                    u-v=w_++w_-,\qquad w_\pm\in K_{C\theta^{\pm1}}.
$$
The projections at the two places are forced. They are
$$
 \begin{array}{c|cc}
        &+&-\\ \hline
      w_+&u_*&-v_*\\
      w_-&-v_*&u_*
 \end{array} .
$$
Consequently $u,v,w_+$ are independent even modulo $K_C+\langle\eta\rangle$. In fact the restrictions of $a u+b v+c w_+$ are $(a+c)u_*+b v_*$ and $a u_*+(b-c)v_*$. If both lie in the central local space, $a=b=c=0$.

### Rank consequence of the exact comparison

Put
$$
     \mathcal H=\{Ad,A/d,Bd,B/d,C\theta,C/\theta\},\qquad
     P_*=\langle\eta,u,v,w_+\rangle.
$$
If the mark is absent from $K_C$ and all six vertices, then
$$
   \dim P_*=4,\qquad P_*\cap K_C=0,\qquad
                  \dim(P_*\cap K_a)=1\quad(a\in\mathcal H).               \tag{54}
$$
For the last assertion a member of $P_*$ locally in $\chi_A M$ at both places must lie in $\langle\eta,u\rangle$ by the two evaluations above. Similarly the $\chi_B M$ conditions give $\langle\eta,v\rangle$. Membership first in $\chi_A M$ and then in $\chi_B M$ gives $\langle\eta,w_+\rangle$, and the reverse conditions give $\langle\eta,w_-\rangle$. Each of these planes supplies its prescribed nonzero actual class at the corresponding vertex. A second independent one would give $\eta$ there.

Use (52) with $t=C$ and with the three directions $d+\rho,d-\rho,\theta$ and the centre. One can include any further directions. Define the integer set
$$
                   \mathcal R=\{R_C\}\ \cup\ \{R_a-1:a\in\mathcal H\}.
$$
Then absence on the seven indicated twists forces
$$
 \boxed{\quad
 q_{\mathcal D}+\sum_{i\in\mathcal D}\nu(B_i)-\nu(P_{\mathcal D})
           \ \ge\ 4+\max\mathcal R-\min\mathcal R+\dim(V/Y).
       \quad}                                                             \tag{55}
$$
To prove this, $P_*$ belongs to $X'$ by the actual points. Also $T$ lies in all seven point spaces, hence is disjoint from $P_*$. Write $m=\dim M(k)$. Formula (54) gives
$$
     \dim X'\ \ge\ 4+m+\max\mathcal R,\qquad
     \dim T\ \le\ m+\min\mathcal R .
$$
The second inequality uses the one nonzero point class outside $T$ at each of the six vertices. Now apply (52). In particular a value below four suffices for the mark, and equality at four forces **all six** ranks to be exactly one higher than the central rank. It also forces $V=Y=K_C=T$, since equality at four makes $\dim T=m+R_C$.

This lower bound has an arithmetic source in the distinct local projections of an actual point decomposition. The sum of the two projections alone does not see the fourth direction. There is still no estimate giving the needed upper bound for the left side of (55).



## 36. Adding the three independent families of torsion Kummers

For the no-Eckardt construction the prime of §35 can be chosen to give the stronger inequality
$$
 q_{\mathcal D}+\sum_i\nu(B_i)-\nu(P_{\mathcal D})
   \ \ge\ 4+3\dim M(k)+\max\mathcal R-\min\mathcal R+\dim(V/Y)             \tag{56}
$$
if the mark is absent on the seven twists. The geometric choice below prevents the two observed vectors from being absorbed by rational torsion.

### Choice of limiting pair

Work with ordered simultaneous planes before ordering the three marked points. A geometric component of interest reaching one transverse tritangent pair reaches every such ordered pair. Indeed fixing the first tritangent plane, the vanishing of its scalar gives the irreducible sextic of [exchange_deep.md, §26](exchange_deep.md). Every pair with that same first plane and no shared line lies on this boundary. At such a pair the intersection is transverse, the $a_i$ are nonzero and the $b_i$ distinct by (46)–(47) of that note. The second plane is recovered by those equations. The parameter surface is smooth there by §23.3, with the two scalar functions as parameters. Thus the component contains the boundary curve through the pair, and irreducibility propagates to every pair with the first plane fixed. One can equally fix the second plane. The bipartite graph of allowed ordered pairs is connected since each plane excludes just itself and the twelve others sharing a line. Its degree is $32$ on each side with $45$ vertices per side. Thus the geometric component containing these pairs is unique and descends. The subsequent incidence with a point on the line adds a rational parameter.

Let $G$ be the line group over the initial ground field and $H$ its normal subgroup generated by elements of three-power order. In the no-point case $\dim M^H\le3$. Indeed a nontrivial three-Sylow subgroup is necessary since otherwise a line is available over a prime-to-three field. The action on $M$ detects its nontrivial elements by §27, as an element fixing every tritangent fixes every line. A nontrivial unipotent isometry cannot differ from the identity by a rank-one map. Otherwise write it as $1+u f$ with $f(u)=0$. The isometry identity gives $(u,x)=0$ for $x\in\ker f$, so $(u,-)$ is proportional to $f$, whence $(u,u)=0$. The same identity on a vector with $f(x)=1$ then gives $(u,x)=0$ as well, contradicting nondegeneracy.

Choose the first plane with vector outside $M^H$ and the second one outside the span of that space and the first vector. Any subspace of dimension at most four contains at most $27$ projective vectors of square $-1$. If the form represents that value, take a vector of that square as first basis vector, giving at most two choices of its coefficient for each choice of the rest. Divide by two for signs. There are $45$ planes for the first choice and $32$ for the second. The independence modulo $M^H$ holds after arbitrary simultaneous Galois conjugation since $H$ is normal.

Keep the action of $H$ in the Hilbert specialization. Before adjoining the discriminant of the marked triple the chosen component is geometrically integral by propagation and the existence in §25 of the other note. Adjoining that discriminant root and $\mu_3$ can lose at most quadratic factors of the line action. The final auxiliary orientation remains nonsquare even after extending geometric constants by §34. Taking the composites with the line field in the Hilbert conditions therefore retains $H$ throughout. Indeed each intermediate subgroup of index at most two contains every element of three-power order of the preceding group. At the split prime use the chosen boundary pair. We now have $m_1,m_2$ independent modulo $M(k)$, even allowing ordering signs.

### The enlarged point space

Inside $X'$ take
$$
         P^{**}=P_*+\delta_C M(k)+\chi_\rho M(k)+\chi_\theta M(k).
$$
Here $\chi_\rho M(k)$ belongs to $X'$ by subtracting Kummers of the same torsion points on the $Ad,Bd$ twists. The $\theta$ component follows similarly from $C\theta$ and $C$. The twisted action on $J_1[3]$ gives the asserted differences even for torsion points whose divisions are not rational.

Modulo local coefficients in $M(k)$ the calculation in §35 still detects the three independent classes $u,v,w_+$. After these have been removed the evaluations of the displayed torsion terms are
$$
    \chi_C n_0+\chi_\rho(n_1+n_2),\qquad
    \chi_C n_0+\chi_\rho(n_1-n_2)
$$
with $n_i\in M(k)$. Thus they contribute $3m$ independent directions, $m=\dim M(k)$. As $\eta$ is missing, $\dim P^{**}=4+3m$. Every member of $T$ evaluates to zero at both places by local transversality, so $P^{**}\cap T=0$.

Membership in $K_C$ forces the coefficients of $u,v,w_+$ to vanish by reduction modulo the rational torsion coefficients in the local test of §35. It then forces $n_1=n_2=0$. Consequently $K_C\cap P^{**}=\delta_C M(k)$, of dimension $m$. At any other vertex the analogous local tests first leave only the corresponding plane through $\eta$ from §35. On the displayed torsion terms membership in the prescribed local twist imposes $n_1+n_2=\pm n_0$ and $n_1-n_2=\pm n_0$, with signs fixed by the vertex. There are at most $m$ remaining dimensions. Since the mark is missing, $\dim(K_a\cap P^{**})\le m+1$. Each endpoint contains its own $m$ independent torsion Kummers and its prescribed point class independent of those even modulo $T$, by the same two local tests. We obtain
$$
      \dim X'\ge4+3m+\max\mathcal R,\qquad
      \dim T\le\min\mathcal R.
$$
This proves (56) by the exact equality (52).
