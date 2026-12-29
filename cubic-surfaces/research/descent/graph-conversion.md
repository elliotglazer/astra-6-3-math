> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Converting a mixed scalar graph to the paired two-row graph

Research note, 26 December 2026. References to C14, C15 and C29 are to `continuation/` in the earlier working archive. Use `paper/aone.tex` for signs, graph and mark and the adjacent `twist-sieve.md` for the two ordered additive divisions. In this note $E$ denotes the pure middle subspace $E_0$.

## 1. What can be converted

A conversion by keeping every old first group is impossible. The single negative-prime exchange in `twist-sieve.md` §4 preserves even joint local conditions, so in particular preserves the mixed row $(h,g\beta)$. Instead one can change a local comparison **before** selecting the global first groups. The new choice makes $gy$ impure and permits cutting out $(h,g\beta)$ at the same time.

Here are three results.

* Sections 2–4 give a linear criterion with necessity and sufficiency for the private-test construction with full scalar plane projection. In the zero-index mixed case with two suitable active sites, just change the prescribed $y$ at one of them and rebuild the relaxed image. With one active site there is a further rank test, which need not hold.
* Section 5 shows that under the rational ordered Picard assumptions, a mixed graph forces an active tame place. The exclusion of a wild source of its nonzero $g\beta$ cost works over **arbitrary local extensions** under these assumptions.
* Sections 6–7 give a replacement using a new field. Under the rational ordered local inputs of C14/branch-field.md §7 with an active factor of degree at most two one can take a quartic field, with every original bad completion containing the cyclotomic sign field locally. The initial pair of indices is then $(1,1)$, so a single removable negative prime gives $(0,0)$. This deals with an old mixed profile having any even $j$ by discarding its old field and graph. It uses the paired seed, prime, finiteness, geometric and local inputs below. It is not an implication from `aone:mixed` as stated.

No extra independent quadratic action on the rational line group is used. The different-sign route of `opposite-selmer.md` §§3–8 concerns a different group. Here both additive characters survive, and both become genuine by ordering two additive divisions on the **same terminal twist**.

## 2. Exact leading tests

Use the direct sums of local spaces $U,U^*$ for the two characters $1,\chi$ with perfect Tate pairing. Let $D\subset U$ be the scalar first condition and $L\subset U^*\oplus F U$ the threefold grade-$B$ first condition, $F=\langle f,g\rangle$. Use the fixed diagonal unit metric for the pairing on the plane. Write
$$
 \begin{aligned}
 E&=\{m:(m,0)\in L\},& T&=\pi_e L,& \Pi&=\pi_F L,\\
 G&=\pi_e(L\cap(U^*\oplus F D)),&
 \Xi&=\{a:(0,a)\in L\},&
 C(a)&=[m]\pmod E\quad ((m,a)\in L).
 \end{aligned}
$$
Take the old indices $d_E=\dim A_E-\dim B_E$ and $d_B=\dim B_P-\dim A_P$ **both zero** for the target. Write $R=\langle\alpha,\beta\rangle\subset D$, $S=\langle\tau,y\rangle\subset D^\perp$, both two-dimensional, and $\sigma=\tau+\rho$ independent of $y$. Require $FD\subset\Pi$, $\alpha,\beta$ annihilating $G$, and the local torsion rows and marked first row
$$
 t_e=(\sigma,-G_{\rm met}^{-1} f\alpha),\quad
 G_\alpha=(0,g\alpha),\quad t_f=(-\alpha,f\tau),\quad t_g=(0,g\tau).
$$
Thus $C(f\alpha)$ is a fixed unit times $[\sigma]$ and $C(g\alpha)=0$. The $t_f$ relation already gives annihilation of $G$ by $\alpha$. We allow $\Xi$ to have a projection outside $FD$.

Let $W=U/D,\ w=\dim W,\ P=\Pi/FD\subset FW,\ p=\dim P$. Set
$$
 Q:P\longrightarrow\mathbf F_3^3,\qquad
 a\longmapsto(\langle a_f,\tau\rangle,\langle a_f,y\rangle,
                                      \langle a_g,y\rangle),\qquad P_0=\ker Q .
$$
The fourth reading against $g\tau$ is zero by $t_g$. The three readings may equivalently be rescaled by the metric. The functional
$$
 B(a)=\langle\beta,m\rangle,\qquad (m,\tilde a)\in L,\quad \tilde a\bmod FD=a
$$
is well defined because $\beta$ kills $G$. Define the projected cost
$$
 \bar C_y:P\longrightarrow U^*/(G+\langle y\rangle),
 \qquad a\longmapsto [m].
$$
We use the following four tests.
$$
 \boxed{\quad
 \operatorname{rank} Q=3,\qquad
 \operatorname{rank}(Q,B)=4,\qquad
 \ker\bar C_y\cap P_0=0,\qquad
 \dim\langle[\sigma],[y],C(f\beta),C(g\beta)\rangle=4\quad}           \tag{1}
$$
The last dimension is in $U^*/E$. When $y\in G$ or $y\notin T$, the third test just says that $\operatorname{im}(\Xi\to P)\cap P_0=0$. Indeed the kernel of the cost to $T/G$ is exactly the image of $\Xi$, by subtraction of a lift over $FD$. This holds automatically if $\Xi\subset FD$. At sign-split places the self-duality of $L$ and $D$ gives this inclusion from $FD\subset\Pi$ alone. The third test also handles $y\in T\setminus G$, where one must quotient out the $y$ direction.

The target is
$$
 \begin{aligned}
 A_E&=R,\quad B_E=S,\qquad B_P=\langle t_e,G_\alpha\rangle,\qquad
 A_P=\langle t_f,t_g\rangle,\\
 \mathcal U&=\langle\alpha,\beta,\theta_f,\theta_g,
                       \mu_1,\ldots,\mu_{p-4}\rangle .
 \end{aligned}                                                     \tag{2}
$$
The two $\theta$ evaluate invertibly on $C(f\beta),C(g\beta)$, and all $\mu_i$ annihilate $G$. Here $H\subset U$ is the additive relaxed image, $J=H^\perp$ the odd image, and $\mathcal U=H\cap E^\perp$. Use injective localization as in `grassmann:formula`. It suffices to work on the recorded places when the other places have the common scalar conditions on all three coordinates.

**Necessity.** If $Q$ has rank below three, another pure plane combination of $\tau,y$ annihilates $\Pi$, independent of $g\tau$. This gives a third row of $A_P$ since $t_f$ has nonzero middle. If $B$ is a linear combination of the $Q$ rows, the factorization, with the metric and cup-order signs absorbed in coefficients, gives $(\beta,\omega)\in A_P$ with $\omega\in FS$. Its middle is independent of $\alpha$. Also $J\cap E=0$ since the two target $B_P$ plane rows are independent. Both $\sigma,y$ are in $J$ and independent, as required for (2), so their classes are independent modulo $E$. A nontrivial combination of the two $\beta$ costs in their span would lift to a new global $B_P$ row.

Finally $H$ projects onto $W^0=\ker(\tau,y\mid W)$ because $J\cap D^\perp=S$. A nonzero $a\in P_0\cap\ker\bar C_y$ has a lift in $\Pi\cap FH$ since $FD\subset\Pi$. Its cost belongs to $G+\langle y\rangle$ modulo $E$, hence is killed by $\alpha,\beta,\mu_i$. Add a combination of $f\beta,g\beta$ to kill the two $\theta$ readings. The resulting plane lifts globally since $\mathcal U^\perp=J+E$, contradicting (2). This last necessity is for the specified private-test profile.

**Leading invariant for the old mixed graph.** Even before assuming full $FD$, the mixed profile of `aone:zerogroups` gives $J\cap E=0$ by independence of its three plane projections. Thus $[\sigma],[y],[h]=C(g\beta)$ are independent modulo $E$. In particular $g\beta$ cannot be pure everywhere. If $f\beta\in\Pi$, then $C(f\beta)$ is independent of these three classes, since otherwise $f\beta$ would lift. When $FD\subset\Pi$ the old plane readings have rank exactly two, since $gy$ is pure, and a relation among $f\tau,fy$ would be a further pure row. Indeed the $j$ additional middle coordinates are independent modulo $\alpha,\beta$. Under the extra assumption $\beta(G)=0$, adjoining $B$ raises the rank to three, by the same factorization argument. These rank implications hold also when $j>0$.

## 3. Sufficiency, including the private readings

Assume (1) and the availability of sufficiently many supplementary split sites of C14/result.md §2, with $\rho\ne0$ unramified, $\tau$ ramified, $\alpha=\beta=y=0$ and direct lines $\sigma,\tau,\tau$. Use both $c_j=0,1$ for $b_j=c_j\rho_j$ when $b,\rho$ are independent. Assume the fixed character orthogonalities from reciprocity and independence of $\tau$ modulo $\rho,b$. The latter is automatic at a negative decrement with $\tau$ ramified and $\rho=b=0$. The supplementary sites have $G_j=E_j$ and no $P$ contribution. They do not disturb (1). If necessary use a further old distinguished direct site with $y=\tau\ne0$ to put $y$ outside $T$ as in C14/paired-graph.md §2. This assignment does not affect $Q,B$ or create new projected inputs. It makes the fourth test in (1) equivalent to independence of $[\sigma],C(f\beta),C(g\beta)$ modulo $E$ on the original data. It needs the actual local comparison, given in the direct situation by the $f$ torsion multiplied by $\lambda$ with the actual third middle correction. There is no longer a $gy$ trial to require.

The dimensions are $\dim H=w$ and $\dim E=w-p$ by the two indices, since $\dim L=\dim E+2\dim D+p$. Choose $\mu_i$ on the ordinary coordinates to annihilate $G,y$ and to complete the restriction of $\beta$ to a dual basis on $\bar C_y(P_0)$. There are precisely $p-4$ of them, by (1). The functional of $\beta$ descends since it kills $G$ and $y$. Choose $\theta_f,\theta_g$ annihilating $E,\sigma,y$ and dual to the two costs, using the last test. The conditions for all these choices are linear on the full odd space, including when $y\notin G$.

Use supplementary coordinates $U_j=A_j\oplus B_j$ with $D_j=A_j$, $\sigma_j=A_j^*$ and $\tau_j=B_j^*$. Under the split identification $B_j$ is the line of $\sigma_j$. Extend each test by $B_j$ coordinates killing $\tau$ and $b$ when independent, using the two coefficient rows $1,c_j$ up to sign, hence killing $\rho$ too. Give each of the $p-2$ new tests an additional disjoint opposite pair of $B_j$ coordinates at equal $c_j$. The private pairs give independence modulo $D$. At the first site of each $\mu_i$ pair, all other $\mu$ entries are zero and its entry is a nonzero multiple of $\sigma_j$. Thus if $Y$ is the proposed span in (2) then $\dim Y=p$ and $Y\cap D=R$.

For clarity, the simultaneous completion works as follows. In the projection to $W^0$ keep the prescribed lifts in $Y$ and add the kernel $R$. We want $H$ annihilated by $\sigma,b$ in addition to $\tau,y$ and mapping onto $E^*$ with kernel $Y$. Write subscript $o$ for entries outside the supplementary sites. Before choosing the supplementary $A_j$ coordinates the readings
$$
 E_o,\quad \sigma_o,\quad b_o-\sum_j c_j B_j^* \ \text{if needed}
$$
are jointly onto on $U_o\oplus\bigoplus B_j$ subject to $y_o=0,\ \tau_o+\sum B_j^*=0$. This follows by duality from independence of $[\sigma_o],[y_o]$ modulo $E_o$ and the supplementary coefficient rows. Modulo their image on $D_o$ these readings are already onto on $W^0$. On extra supplementary directions in the common kernel of $1,c_j$, disjoint from the prescribed $Y$ inputs, choose the old $D_o$ parts of the section to supply that missing image. Now use the independent $1,c_j$ rows on the $A_j$ parts to impose the required annihilations. In these coordinates the old $E_o$ readings and the constrained supplementary readings remain jointly onto. The remaining $A_j$ parts complete an isomorphism $H/Y\to E^*$ by dimension. They can be chosen zero on the specified $Y$ lifts. Consequently
$$
 H\cap D=R,\quad J\cap D^\perp=S,\quad J\cap E=0,\quad H\cap E^\perp=Y.
$$
The image of $\Pi\cap FH$ in $P$ is $P_0$, with kernel $FR$. The tests $\beta,\mu_i$ exclude every nonzero projected input. On $FR$ the $\theta$ matrix excludes both $\beta$ axes. The remaining two directions have the prescribed unique middle lifts. This gives $B_P$ and the zero index gives $A_P$ by torsion. The leading matrices have ranks
$$
 \operatorname{rank}[(\beta,\mu_i)\text{ on }P_0]=p-3,\qquad
 \operatorname{rank}[(\theta_f,\theta_g)\text{ on }(C(f\beta),C(g\beta))]=2,
 \qquad \operatorname{rank}[\text{private readings}]=p-4.
$$

After realization of $H$ by `grassmann:formula`, the common-line sites have zero extra costs and direct comparisons. This is an arithmetic input. It uses the additive line quotient generated by $\alpha,\beta$ and the independent sign. One may globalize the chosen $y$ in this operation. If it has nonzero localization at new common-line sites use the $f$ torsion comparison there. The $\beta$ gauge switch of C15/paired.md §5 can now be applied before the paired interpolation. All private readings are on previously fixed sites. The $\theta$ and $\mu$ tests are literal additive characters through this switch. Thus (2) supplies exactly the data of `twist-sieve.md` (5), allowing the broader sufficient criterion (1).

## 4. Removing the old $gy$ and $h$ together

Use a split tame active place with $\alpha=\tau=\rho=0$, $\beta\ne0$ unramified, scalar line unramified and normalized first condition
$$
 L_v=z^\perp\otimes{\rm unr}+\langle z\rangle\otimes{\rm ram},
                     \qquad z_e z_f z_g\ne0 .
$$
The sign grades identify. Here $E_v=0$, $G_v$ is the unramified line, $\Pi_v$ contains $FD_v$, and $P_v$ is one-dimensional with plane $(z_f,z_g)$ and ramified middle $z_e$. In particular $B$ is nonzero on $P_v$. The local costs are
$$
 C_v(f\beta)=-(z_f/z_e)\beta,\quad C_v(g\beta)=-(z_g/z_e)\beta .
$$
The old $gy$ purity forces $y_v=0$. For the new profile select one such site $v_1$ and put
$$
 y_{v_1}=-(z_e/z_f)\beta_{v_1},\qquad Y_{v_1}=W_{v_1}=0 .
$$
This is an actual comparison by C29/exceptional.md §1. The other choice $y=0,\ Y=(z_e/z_g)\beta,\ Z=W=0$ is available at all remaining such sites. The new $gy$ detects $P_{v_1}$ and only that input if $gy$ was originally pure. The old $f\tau,fy$ rank was already two off $v_1$. Thus the new rank is three.

Suppose first there is another active site $v_2$, with the same normalized ratio $z_f/z_g$ as $v_1$. It supplies a nonzero $B$ reading on the new $P_0$. Independence of the last four costs in (1) follows by comparing the two active components in a possible relation. Indeed rescale the two middle coordinates by the nonzero $C_v(g\beta)$ values. The two cost columns then agree at both, $\sigma$ vanishes at both, and only $y$ differs. Its coefficient must vanish. The other three classes were independent already in the old mixed graph. The same conclusion works for arbitrary two ratios if the distinguished $y\notin T$ site of §3 is used. When $\Xi\subset FD$, use that site also if needed for the third test. More generally, require the third test of (1) directly. This proves the conversion with the ranks above for any old $j=0$ profile with the stated full-projection, orthogonality, comparison and supplementation inputs.

With **one active site** the exact extra requirement on $B$ is
$$
       B\big|_{P_{\rm rest}}\notin
       \operatorname{span}\bigl((f\tau)|_{P_{\rm rest}},(fy)|_{P_{\rm rest}}\bigr).
                                                                    \tag{3}
$$
Here $P_{\rm rest}$ omits the changed site. In fact $gy$ forces the $v_1$ component of $P_0$ to be zero. Therefore (3) is equivalent to the second test of (1). The fourth test is independently needed unless the distinguished site is used. When the remaining inputs are tame coupled ones, normalize $f\tau$ to the constant row. Then (3) reads
$$
                 \operatorname{rank}(1,s,r)=3,\qquad
        r_i=\beta(I_i)/\alpha(I_i),\quad s_i=y(I_i)/\tau(I_i).
$$
The equality uses $t_f$ and the local proportionality $\beta=r_i\alpha$. Two slopes alone do not imply this rank. For instance two coupled inputs $r=(0,1)$, $s=(0,-1)$ and just one active place give $p=3$. Even with the distinguished site, (3) fails. After changing $y$ the resulting $(\beta,\omega)$ of §2 is an actual forced opposite first row. In particular a private middle test cannot repair this lack of rank.

For zero indices there is also a simple way of getting the second copy **from the old field**. Suppose the old profile has a removable negative good ramified place as in `twist-sieve.md` §4. Use a quadratic extension disjoint from the fixed data splitting completely at all recorded places, including infinity. The indices change from $d$ to $1+2(d-1)$ by the invariant dimension formula, so both become $-1$. Restore unramified scalar at just one of the two copies of the removable place, giving both indices $0$ again. Its line characters and $y$ were zero and the replacement is direct. Keep the other copy for the final exchange. All ranks on the previous coupled and active summands survive and now one may change just one active comparison. Realize the new scalar and graph by the initial correction and Grassmann operations. This argument uses the original no-defect and orthogonality hypotheses. For original $d_B=-j$ the same procedure gives $-2j$ on that index and does not remove a positive $j$.

## 5. A mixed rational profile forces a tame active place

This section requires the ordered rational Picard model of `scalaratthree`, `scalarzero:opposition` and `alocal:beta`, the first-kernel Kummer identification with this model over the local sign field through a prime-to-three map, and the tame rank-one and toric-quotient inputs of C14/result.md §3. In particular the labels have the conjugation stated there and the three reduced norms agree. The weak hypotheses of the abstract `aone:mixed` do not by themselves identify such a model.

### First-letter exclusion at three after arbitrary extension

Let $K=\mathbf Q_3(\zeta)$, and take the labels $x,y_0,0,1$ over $K$, with $\bar x=1-y_0$, $\bar y_0=1-x$. Here $y_0$ is a label, unrelated to the odd first class $y$. Use the Picard model
$$
             W_0^3=c\,T(T-1)(T-x)(T-y_0).
$$
At **any** finite extension of the base completion, assume $\alpha,\beta$ locally scalar Kummer and $g\alpha$ pure. Pass to its compositum $F$ with $K$. I claim that $g\beta$ is pure there and hence in the original grade by restriction and normalized corestriction.

By `alocal:beta` write $\beta=c_1\alpha+u$ over $K$ with $u$ unramified. If $u$ restricts to zero the claim follows at once. Otherwise $u$ is a nonzero unramified scalar first Kummer over $F$. The pairing with the torsion character $\tau$ gives zero, so the scalar coefficient class $C=[c]+[x\bar x]$ is a unit class. Indeed $\tau$ is a fixed unit times $C$, and the unramified character tests valuation. The line action over $K$ is nontrivial. Thus the opposition is a unit class by `alocal:beta`. This implies $[x\bar x]$ is a unit class by `scalarzero:opposition` and $[x\bar x]=[y_0\bar y_0]$, so $[c]$ is a unit class too.

In fact the valuations of **every pairwise label difference** are divisible by three in $K$. This holds for $x-y_0$ and $1$ by the compression. The four cross valuations of $x,y_0,x-1,y_0-1$ are equal modulo three. For $x/y_0$ and $x/(x-1)$ this follows from anti-invariance of the cube classes, and $y_0-1=-\bar x$. Their sum is zero modulo three by the opposition, proving the assertion. This property persists over every extension.

For a finite extension $F'/F$ and a nonbranch affine point over $F'$, use integral valuations and write $d_i=v_{F'}(T-t_i)$ for the four labels. Every $d_i$ below the maximum $d$ equals some pairwise difference valuation, by comparison with an index attaining $d$. The number $a$ of indices attaining $d$ is $1,2$ or $4$. Indeed this set is an entire equivalence class of the four labels under $v_{F'}(t_i-t_j)\ge d$. Label conjugation preserves that relation and has permutation $(12)(34)$ after ordering the two pairs. Any class of size three would be stable since its conjugate intersects it, impossible for that permutation. This uses the conjugation on the original labels only. No involution on $F'$ is needed. The equation of the point now gives
$$
                         0\equiv\sum d_i\equiv a d\pmod3 .
$$
Consequently every $d_i$ is divisible by three.

All three Picard evaluations, ratios of these factors as in `scalarcluster:split`, are therefore unit classes. Norms of the evaluations from closed points still have valuation divisible by three. Divisor classes can be represented away from the finite branch set and infinity by moving divisors, or evaluated by continuity there. Thus the full local first Kummer of the Jacobian over $F$ consists of unit classes in each coordinate. By self-duality in the split grade, **every pure unramified axis** belongs to that first space, since an unramified character annihilates units. In particular $gu$ is pure. Adding $c_1g\alpha$ proves the claim. This is just a first-letter assertion. It does not promote arbitrary second lifts to pure ones.

### Passage to a tame site

By §2 some completion has nonzero $C_v(g\beta)$. Infinite places and places over three have been excluded. After restriction to the local sign field the cost must still be nonzero, since a pure lift there descends by the normalized norm. Over this field the tame scalar line is one-dimensional. Thus $\alpha_v=0$ and $\beta_v\ne0$, since $g\alpha$ is pure. The torsion $g\tau$ shows likewise $\tau_v=0$. The ordered tame calculation of C14/result.md §3 now gives the rank-one active condition of §4. Trivial inertia or the full unramified first condition would have made the cost zero. In particular $\beta$ is unramified, $\rho=0$ here, and the required second comparison is given by C29/exceptional.md §1.

One may either use the resulting sign-extended local field or observe that the active place on the given graph must already split the sign. In the latter argument the ramified projection of $L$ over the sign extension is spanned by $z$. It is stable under the descent involution. That involution acts by opposite signs on middle and plane times the common scalar on the ramified character line. A vector with nonzero coordinates in both cannot span an invariant line. This argument assumes the stated signed grade action on those axes.

If the original mixed working field was an extension of $\mathbf Q$, the presence of this local factor suffices for the new schedule. One can also locate the same tame inertia over the original sign-extended tangent field, a compositum of quadratic fields. At the underlying prime, on that original field the scalar line contains $\alpha,\beta$ by the original local comparisons and C14/scalar-audit.md §3. Restrict further to the compositum with the active completion. The surviving $\beta$ cannot die in this last extension of the active completion of degree prime to three. Thus the original $\alpha$ was zero, since otherwise $\beta$ was proportional to it. The normalized inertia is nontrivial already there, as its restriction is nontrivial. By the normalized inertia and toric hypotheses of C14/result.md §3, setting $\tau=0$ on that split-sign field gives the two active comparisons. This last descent of the local input requires those hypotheses over the original field.

## 6. A split schedule that erases the old index difference

Work first over a general base $k$ with independent sign. Suppose a fixed even $N$ prime to three allows the following local packages over every old finite prime, including three and the bad primes. Each package has total degree $N$ over the base completion and consists of fields containing the local sign field. Require actual comparisons and the conditions of §§2–4 on their direct sum, with the two active copies or equivalent rank tests. Use only complex completions over real places. Approximation on monic polynomials, with an Eisenstein condition at one additional good prime unramified in the fixed normal closure, gives one degree-$N$ field $k'$ disjoint from that closure. Local factor specifications are open by separability. Any nontrivial intersection with the fixed closure would be both totally ramified and unramified at the extra prime. In particular $\zeta\notin k'$ despite local sign splitting at all recorded places. Good reduction and unramified first conditions remain good at the extra prime.

For $d_E,d_B$ the global invariant contributions are $(1,1)$. At a sign-split place over three of absolute degree $n_v$, self-duality gives contributions $(n_v/2,3n_v/2)$, since the dimension of local degree-one cohomology per coordinate is $n_v+2$ and the invariant dimensions are $1,3$. The complex places contribute $(-1,-3)$ apiece, cancelling exactly. Split tame sites have zero contribution. Unramified good sites elsewhere also have zero contribution. This calculation is independent of the indices on the old field. At one good negative prime $r$ splitting the lines, take the scalar ramified with zero comparison, and $y=0$. The additive scalar condition becomes zero and the odd middle full, with both additive plane conditions zero. The contributions are $(-1,-1)$ since the invariant dimensions there are $1,2$. Therefore
$$
                            (d_E,d_B)=(0,0).
$$
This very prime is removable for the paired interpolation. No additional wild donor is required. The sign-split direct supplementary places and the positive scalar correction leave both indices unchanged. For the initial scalar use `middlestart.tex` lines 141–184 with additive line quotient $\langle\alpha,\beta\rangle$. The imposed old scalar classes pair locally to zero with this quotient and all new prescribed ramification splits the lines. Thus the required functional can be cancelled on the positive line kernel. This uses the initial class-group and sign-separation inputs there.

This avoids the negative contribution $1-N$ from merely repeating an old zero-index profile. The local fields at previously nonsplit places are chosen to contain the sign. A literal split-completely extension at those places would retain the old negative contributions.

### Specialization to the rational ordered model

Use the original rational comparison inputs of C14/branch-field.md §7, in particular the split-sign tangent algebras, local classification and availability of the indicated replacement scalars. With an active factor of degree one or two, $N=4$ over $\mathbf Q$ suffices. Each quadratic tangent algebra tensored with the quadratic cyclotomic algebra has degree four. At the active prime repeat a suitable factor at least twice. One may use the rational split-sign field there when the ordered inertia calculation holds over it, or any active factor of degree one or two. Indeed for a rational nonsplit prime the same invariant-line argument of §5 excludes this rank-one active condition when the signed first action and the scalar $\tau=0$ descend there. If a particular application only verifies the active comparison over a degree-four factor, use $N=8$ and repeat all packages twice. Neither the indices nor the rank argument requires degree four specifically.

Here are the local rank checks. They separate exactly which local facts enter the schedule.

* Away from three, choose the coupled comparisons of C29/tame.md when $\alpha$ ramifies. On each such summand $f\tau$ is nonzero on the projected input, $gD$ is pure, $\sigma=\tau$ and $C(f\beta)$ is $-r[\sigma]$ in the common normalization, $r=\beta(I)/\alpha(I)$. Either sign of the scalar gives the allowed $s=y(I)/\tau(I)=r-b(I)/\tau(I)$. At the two active sites use §4. At the unramified and line-zero remaining places use the direct choices of C14/branch-field.md §7.
* For ramified $\alpha$ at three keep the original split-sign comparisons and the adjusted frame of C29/wild.md, so $\beta$ is unramified. Use the two inner Lagrangians of `alocal:deepfull` with intersection the unramified line $U_{\rm nr}$, and the outer $g$ space equal to the scalar one. The sum of the inner spaces is $U_{\rm nr}^\perp$, all unit classes, and contains $D$. Thus $FD\subset\Pi$. In the split grade $E_v=U_{\rm nr}$, the pure $f$ part is $U_{\rm nr}$, and the projected $f$ contribution has dimension $\dim D-1$. It is one over $\mathbf Q_3(\zeta)$ and **two** over $\mathbf Q_3(\zeta,i)$ when using that entire field as a split completion. This differs from the dimension after a nonsplit descent. The marked lift minus the pure two-letter $g\alpha$ lift, followed by subtraction of the pure middle $\beta$, gives $y\in U_{\rm nr}$. Hence $fy$ is zero on this contribution, while $f\tau$ is nonzero since the allowed coefficient is outside $U_{\rm nr}$. Also $[\sigma]\ne0$ since $f\alpha$ is not pure, and both $\beta$ costs vanish. These assertions use the ramified coefficient exclusions of C29/wild.md and the intersection calculation of C29/independence.md.
* For unramified $\alpha$ at three use the zero-defect choices of C29/border.md §§2–4 and C14/isolated.md. Where indicated, substitute two copies of $\mathbf Q_3(\zeta)$ for the degree-four field. At the nonzero unramified line the two pure planes contain $FD$, and the pure middle contains $U_{\rm nr}$. At a zero line take the zero mark comparison and the specified direct plane choice. No preservation of an original fourth test is needed.
* On these summands $\beta$ kills $G$: at coupled sites by proportionality to $\alpha$, at active sites by unramified isotropy, at the wild ones by the pure unramified middle and the split identification, and at the other direct sites by the indicated first spaces. The torsion gives the corresponding assertion for $\alpha$. At all split sites $\Xi\subset FD$ follows from $FD\subset\Pi$ by duality.

For ramified $\alpha$ at three, some tame coupled place has $r\ne0$ because the nonzero adjusted rational $\beta$ is unramified at three and can ramify away from three only at a coupled place. Choose the scalar sign giving $s\ne0$. Together with the wild $f$ input this yields rank two on $f\tau,fy$ before the active sites. For unramified $\alpha$ at three both additive characters are unramified there by `alocal:beta`. Two distinct tame slopes occur, since otherwise a nonzero combination would be everywhere unramified over $\mathbf Q$. The choice of signs permits distinct $s$ values, since the sets of possibilities $r_i\pm b(I_i)/\alpha(I_i)$ for two distinct $r_i$ cannot both be the same singleton. In either case $[\sigma]$ and $C(f\beta)$ are independent on those ordinary summands. The two active copies finish (1). Use (2) and the preceding schedule. No bound on the number of ordinary projected inputs enters the argument.

In particular the mixed condition forcing one active prime suffices here together with the cited rational local hypotheses. There is no assumption that the old $j$ additional rows can be erased at fixed local indices. The construction does not retain the old twist, its old field, or its old global $y$.

## 7. Terminal tests and scope

Take the actual signed lattice, integral recombination, local multiplications and pairing hypotheses of `twist-sieve.md` §§5–6. To make the arithmetic dependencies explicit, assume the common scalar seed for $\alpha,\beta$ of its §1, given by C29/mordell.md for its coherent nondegenerate rational labels. Taking linear combinations of those rational points permits an adjusted $\beta+c\alpha$. Assume the scalar parametrization and interpolation there, including ordinary Schinzel for the resulting one polynomial of degree $18[k':\mathbf Q]$ with its indicated local hypotheses, and the stated final three-primary finiteness. This is degree 72 for the quartic choice. It is a different arithmetic input from the ordered single norm-plane theorem in the original mixed proposition.

After realizing the exact graph, first arrange the fixed $\beta$ test by the frozen switch of C15/paired.md §5. This requires the independence of $\tau,y$ modulo $\rho,b$, the literal additive tests and the commutator choices in that reference. The active pair with its two different $y$ values and the negative decrement ensure this independence when the two active completions have identical fixed data. At the auxiliary sites the common-line comparison uses the actual $f$ middle correction. No mixed secondary charge is needed. With $d\kappa=C_0$ as in `twist-sieve.md` (6), order the local division above $\beta$ so its second letter $\Delta_v$ gives
$$
       \sum_v\operatorname{inv}_v\bigl(\mu_i\cup(m_v-\kappa-\Delta_v)\bigr)=0
       \qquad(1\le i\le p-4).
$$
The private matrix is diagonal with units $\pm\operatorname{inv}_v(\rho_v\cup\tau_v)$ up to the chosen nonzero normalization, because the division above zero may be changed by the kernel point. These choices do not change the ordered $\alpha$ data. The first groups transfer unchanged by the negative exchange. Both additive generators are now genuine and the remaining unknown odd scalar kernel has dimension at most one after removing the torsion. It vanishes by alternating parity and $\lambda^2=-3$, so $y$ is genuine.

The actual local last plane discrepancy is in $FD$ and its middle cost lies in $G/E$. This is why all the $\mu_i$ were chosen to annihilate $G$. The global trial $m^0=\kappa+\Delta$ then gives the prescribed private tests. The $\alpha$ test is the torsion identity and the $\beta$ test has been paid. The two remaining tests respond to the genuine scalar shifts $\lambda^2 f\beta,\lambda^2g\beta$ by the invertible matrix of §3. Pure-middle Poitou–Tate therefore gives the matched third letter. On the threefold $A_P$ is exhausted by torsion and only one $B_P$ dimension remains after torsion. The same parity calculation annihilates both finite obstruction groups. The resulting lift is genuine, subject to the indicated global and local comparison, finiteness, exact graph and descent hypotheses.

**Limits.** Fixed-index conversion to (2) fails when $j>0$. A change of $y$ that leaves $gy$ pure cannot yield (2), and a change at the only active site can fail (3). Raw $FD$ defects can cause an unknown last scalar coordinate to have no middle lift at all. The linear criterion does not establish that these defects disappear over an arbitrary field or handle a graph with independent sign on the plane. The wild argument uses the rational label involution and the unit opposition conclusion. The field replacement uses further split local packages and the common seed. Neither the local classification nor the prime-value and finiteness inputs follow from the abstract ranks. No counterexample surface or unconditional arithmetic result is asserted.

## 8. Finite checks

I tested the ranks by direct linear algebra over $\mathbf F_3$ in memory. The following is a reproducible specification. At each split site use $u,d$ for the additive unramified and ramified coordinates, and $O(a,b)=(b,-a)$ as the odd functional for a character with physical coordinates $(a,b)$. Put $t=O(0,1)$ and $n=O(1,0)$. Write a local row as (middle, $f$, $g$).

* Take $m=2,3,4$ coupled summands with slopes the first $m$ entries of $(0,1,1,2)$, $s=-r$ or the same except $s_3=0$ when present. Use $D=\langle d\rangle$, $\alpha=d,\ \beta=r d,\ \sigma=\tau=t,\ y=s t,\ b=(r-s)t$. Span $L$ by $(-t,d,0),(0,0,d),(n,u,0)$.
* Take $a=1,2,3$ active summands of sign $\epsilon=\pm1$. Use $D=\langle u\rangle$, $\beta=u$, $\alpha=\tau=\rho=b=0$, and span $L$ by $(-n,u,0),(-\epsilon n,0,u),(t,d,\epsilon d)$. Take $y=0$ or switch just the first to $-n$. The old $h$ equals $-\epsilon n$ on each active summand.
* Take $p+10$ direct summands, $p=m+a$. Use $D=\langle d\rangle,\ \sigma=n+t,\ \tau=t$, $L$ the direct sum on $\sigma,d,d$, $\alpha=\beta=0$. Give independent $b=n$ and old $h=\sigma$ entries on the third-last and second-last direct summands respectively, and optionally $y=t$ on the last, with the other entries zero. On the first $p-2$ direct sites prescribe the identity matrix against $t$ for the new tests. Solve the linear equations of §§2–3. In the old graph keep $h$ as an annihilator, one cost test on $f\beta$ killing all active $G_v$, and $p-3$ further tests. In the new graph use the two cost tests and $p-4$ further tests. Complete the span in the prescribed annihilators, checking $\dim(H+D)=\dim U-2$ and $H^\perp\cap E=0$ exactly.
* Compute $B_{\rm rel}=J\oplus H\oplus H$ and use the dimensions of $B_{\rm rel}\cap L$ and $(B_{\rm rel}+L)^\perp$. Test membership and independence of the displayed rows separately and the ranks of the three matrices in §3. The signs of the two plane functionals reverse when using the middle-first dot-product convention.

Across the 72 parameter settings including both third-entry choices for $m=2$, 48 old and 56 new graphs passed the rank conditions. All 104 passing constructions gave the exact expected intersections, $(3,3)$ before and $(2,2)$ after. Forty settings passed both. In eight settings the old graph passed but the new one failed the $B$ rank. All eight had a single active site. Sixteen passed only the new checks and eight failed both. These are first-space calculations and include repeated parameter choices, without any inference about realizability by curves.
