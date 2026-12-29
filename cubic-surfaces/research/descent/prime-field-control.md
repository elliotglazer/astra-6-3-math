> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# A quadratic specialization for density one in issue 3

Research note, 26 December 2026. This extends the rational split-prime argument of [conductor_three.md](../antecedents/conductor_three.md) to the whole progression in issue 3, with a change of the fields over which elliptic finiteness is assumed. All statements here are proposed proofs for review.

## 1. Statement and limits

For a prime \(r\equiv2\bmod7\), write \(X_r\) for the smooth cubic surface
\[
 441b^3-42b(x^2+xy+y^2)+5x^3+12x^2y-3xy^2-5y^3+3r^2z^3=0.
\]
For \(r>13\) set
\[
 M=\begin{cases}5&r\equiv2\bmod3,\\13&r\equiv1\bmod3,\end{cases}
 \qquad D=Mr,\qquad K=\mathbf Q(\sqrt D).
\]

**Proposed theorem.** For some absolute \(\epsilon>0\), with at most
\[
 O\!\left(R\exp(-(\log R)^\epsilon)\right)
\]
exceptions among primes \(r\le R\) in this progression, there is an explicit smooth fiber over \(K\) on which the two 3-isogeny Selmer groups consist of a single line each. One line is the given cubic character and the other is torsion Kummer. The exception bound and these Selmer assertions use no simultaneous prime-values conjecture. Assuming finiteness of three-primary Sha for the two elliptic curves over \(K\) on the successful fiber, \(X_r(\mathbf Q)\ne\varnothing\). In particular this gives relative density one under elliptic three-primary finiteness over the indicated real quadratic fields.

No decision for every individual input follows. A slower qualitative proof is available by keeping the auxiliary lists fixed, using a one-dimensional upper-bound sieve in §5 while counting prime discriminants times fixed constants, and finally enlarging the lists. The proof below instead lets the lists grow slowly. This avoids the discriminant sieve entirely.

The point of the construction is that \(K\) absorbs the ramification of \(r\), while the norms of the two outputs have **linear** shifts in \(r\). New 3-classes in \(K\) can occur. They are removed by local tests on a short list of primes. A missed nonzero class would give a cubic field whose discriminant is \(r\) times a fixed constant and which misses every prescribed test. A direct count of binary cubic forms bounds all such fields. This replaces the rank-one ray hypothesis of prime-values.md §3 on this density-one family.

## 2. The parameter and the two norm polynomials

Use the norm coordinates in [conductor_three.md](../antecedents/conductor_three.md) §§2–3. The cyclic cubic field \(L\) has character \(w=\chi_3+\chi_7\), where the characters of conductors 9 and 7 take 2 to \(1\in\mathbf F_3\). With \(T=\operatorname{Tr}(\eta)/3\), the section \(z=3tb/r\) of \(X_r\) is
\[
 N(\eta)=aT^3,\qquad a=-\frac{49r+81t^3}{392r}.
\]
Here \(N\) is from \(LK/K\). Choose a positive integer \(h\) prime to \(42Mr\) and put
\[
 y=\sqrt D,\qquad t=\frac{2y}{Mh},\qquad
 a=-\frac{49M^2h^3+648y}{392M^2h^3},\qquad
 a-1=-\frac{9(49M^2h^3+72y)}{392M^2h^3}.
 \tag{1}
\]
The letter \(y\) in (1) denotes the quadratic generator only. Put
\[
 C=49^2M^3,\qquad b_H=648,\quad b_G=72,\qquad
 P_i(h,r)=Ch^6-b_i^2 r\quad(i=H,G).
 \tag{2}
\]
The norms to \(\mathbf Q\) of the two parenthesized numerators \(49M^2h^3+b_i y\) are \(M P_i\). The two values \(a,1-a\) are nonzero since \(D\) is nonsquare. At an outside rational prime \(q\nmid 2\cdot3\cdot5\cdot7 Mrh\) dividing one output to order one, \(q\) splits in \(K\) and there is just one prime above it where the corresponding numerator has order one. Indeed \(y\) has a specified nonzero rational residue there and its conjugate has opposite residue. The other numerator is a unit at both places since \(648^2-72^2\) is supported on \(2,3,5\).

Use the elliptic curve \(E_a\) and quotient by cyclic coordinate rotation \(\phi:E_a\to E'_a\) of the companion note. Let \(Y,V\) be the respective primary and dual groups on the constant module \(\mathbf F_3\) and on \(\mu_3\). A Kummer primary \(w\) gives a point of \(X_r(K)\). The dual boundary of the order-three rotation point is \([a]\) up to sign. These identifications and local Tate orthogonality are unchanged over \(K\).

### Local conditions independent of the terminal outputs

* The prime 3 splits since \(D\equiv1\bmod3\). The primary image at both places is full. In fact \(c=-8a=1+81t^3/(49r)\) satisfies \(v_3(c-1)=4\). The polynomial \(Y^3+6Y^2+2Y-c\) is irreducible separable modulo 3, giving the unramified line by trace and norm. For a ramified line let \(\alpha\) be a root of \(g=Y^3+6Y^2+3Y-1\). Its discriminant is \(729\), and the Newton polygon of \(g(1+X)\) gives valuation \(2/3\) for \(\alpha-1\), so the local field is cyclic and ramified. Also \(v_3(g'(\alpha))=2\), since \(g'=3((Y+2)^2-3)\). Substitute \(Y=\alpha+9Z\) in \(g+1-c\) and divide by 81. This integral polynomial has a unit linear coefficient and higher coefficients in the maximal ideal. Hensel lifting gives a nearby root in the same cubic field, still generating it. This checks the exact order-four case without a strict Hensel inequality. Both fields supply trace \(-6\) and norm \(c\), giving the two independent local classes.
* The prime 7 is inert since \(r\equiv2\bmod7\) and \(M\) is a nonsquare there. The primary condition is the line of \(w\). Indeed \(t\) is a unit and \(49a\equiv-2t^3\bmod7\). The element \(7+\pi u\) in the companion note §2 works over this completion as well, since \(\pi^3/7\) has unit class \(-5\) and \((-2)/(-5)\) is a cube modulo 7. This realizes \(w\), which remains ramified. Its span is the full image since \(v_7(a)=-2\) and the image annihilates \([a]\). Both scalar \(H^1\) spaces are obtained by restriction from \(\mathbf Q_7\), by the degree-two transfer and equality of the local dimensions. In particular there is no negative eigenspace here.
* At \(r\), \(y\) is a uniformizer, so \(a\) and \(a-1\) are units. This gives the unramified pair even if \(w(r)\ne0\).
* At \(M\) we have \(v(M)=2\), \(v(y)=1\), and \(v(a)=-3\). At the places over 2, \(t\) is divisible by 2 and \(v(a)=-3v(2)\). At the prime divisors of \(h\) we have \(v(a)=-3v(h)\). These negative multiples of three give good reduction. Namely replace \(T\) by \(uT'\) with \(v(u)=-v(a)/3\) in \(xy(3T-x-y)=aT^3\). The special fiber is smooth by the three distinct factors at \(T'=0\) and the unit coefficient of \(T'^3\) away from characteristic 3. The isogeny conditions are unramified.
* All other finite places with unit \(a\) and \(a-1\) are good. There is no archimedean cohomology. At a simple \(H\)-zero the primary image is zero. At a simple \(G\)-zero it is full, which is already unramified over a degree-one prime \(q\equiv2\bmod3\). These are the elementary trace–norm computations of the companion note §3. Below only degree-one places are used for such changes.

## 3. The extra classes over the quadratic field

Start with the local pair just specified at \(3,7\), and the unramified pair elsewhere. Call the groups \(Y_0,V_0\) and write \(+\) and \(-\) for the eigenspaces of the involution of \(K/\mathbf Q\). The preliminary conditions are invariant, even though \(a\) need not be rational.

On the plus side
\[
 Y_0^+=\langle w\rangle,\qquad V_0^+=0.
\]
The only rational ordinary characters unramified off 3 and 7 are spanned by \(\chi_3,\chi_7\). The 7-line contains \(w\) and excludes \(\chi_3\), since \(v_7(a)=-2\) and \(\chi_3(7)\ne0\). The rational dual classes have support at most 7 after local vanishing at 3, where 7 is a noncube. These arguments identify the plus groups by transfer. Write
\[
 U=Y_0^-,\qquad W=V_0^- .
\]
No assumption is made on their dimension. In fact the overall Euler difference is \(1-2+2=1\), so \(\dim U=\dim W\), but equality will not be needed for the local cuts.

Let \(\alpha\) be the quadratic character of \(K\) and \(\chi\) the mod-three cyclotomic sign. By restriction and transfer the elements of \(U,W\) correspond respectively to classes over \(\mathbf Q\) on
\[
 \mathbf F_3(\alpha),\qquad \mathbf F_3(\chi\alpha).
\]
A nonzero class together with its sign gives a surjection to the affine group \(\mathbf F_3\rtimes\{\pm1\}=S_3\). A proper image surjecting to the sign group has a fixed point and would give a coboundary. The stabilizer of a label therefore defines a cubic field \(F\). Its sign field is respectively \(K\) or \(K'=\mathbf Q(\sqrt{-3D})\).

There is a finite set of nonzero integers \(c\), independent of \(r\), such that every such field satisfies
\[
 \operatorname{disc}(F)=c r.
 \tag{3}
\]
Indeed the classes over \(K\) are unramified off 3, including at 7 where their localization is zero. The affine action is consequently unramified outside \(2,3,M,r\). At \(r>13\) its inertia is a transposition, since it has nontrivial sign and the inertia over \(K\) is trivial. This is tame with cubic discriminant exponent one. Exponents at the fixed remaining primes are bounded, for example by finiteness of local extensions of bounded degree. Also \(c/M\) is a square in the \(U\) case and \(c/(-3M)\) is a square in the \(W\) case.

At a rational prime \(q\) split in \(K\), an unramified \(U\)-class has nonzero reading at either branch exactly when \(q\) is inert in its cubic field \(F\). The same holds for \(W\) if \(q\equiv1\bmod3\), so the sign \(\chi\alpha\) is trivial there. This follows directly from the nonzero translations being the 3-cycles. The readings on the two branches differ by sign with the natural identifications, so either branch detects the class.

## 4. Two lists of auxiliary primes

Fix disjoint lists \(\mathcal H,\mathcal G\) of \(J\) large rational primes each, with
\[
 q\equiv-1\bmod63 \quad(q\in\mathcal H),\qquad
 q\equiv1\bmod63 \quad(q\in\mathcal G).
\]
They avoid \(2,3,5,7,M,r\). They will be common to a whole dyadic interval of \(r\)'s. A member of \(\mathcal H\) is eligible if \(D\) is a square modulo \(q\). A member of \(\mathcal G\) is eligible if
\[
 b_G^2 r/C \text{ is a sixth power in }\mathbf F_q^\times .
 \tag{4}
\]
In (4) the square condition is precisely that \(D\) be a square. For \(\mathcal H\) it alone suffices to solve \(P_H(h,r)=0\bmod q\) since cubing is bijective. For \(\mathcal G\) we use (4) to solve the other congruence.

Suppose the eligible \(\mathcal H\)-readings on \(U\) and the eligible \(\mathcal G\)-readings on \(W\) are injective in the aggregate. Select a basis of the row space in each case. Let \(d_H,d_G\) be the products of the primes on the selected lists, using 1 for the empty product. At each selected prime take a simple root modulo \(q\) and a lift modulo \(q^2\) giving exact order one. At the unselected primes keep both outputs units, for example by taking \(h\equiv0\bmod q\). Also keep \(h\) prime to \(42M\).

Impose the \(H\)-changes of the first selected list. The two original rational characters both vanish there since \(q\equiv-1\bmod63\). Hence \(w\) survives and every changed condition eliminates one dimension in \(U\), with no growth on the opposite side by Poitou–Tate for complementary structures. More precisely the new primary group is the kernel of the selected evaluation rows on \(Y_0\). Their rank equals the number of rows, so the increase in the dual group allowed by the change in Euler difference is zero. The dual group thus remains exactly \(W\). The \(G\)-changes selected from its evaluation rows in turn leave the primary line unchanged and kill \(W\). This leaves
\[
 Y_{\mathrm{pre}}=\langle w\rangle,\qquad V_{\mathrm{pre}}=0 .
 \tag{5}
\]

**Terminal condition.** Require now that \(|P_H|/d_H,\ |P_G|/d_G\) be primes, outside all controlled places, with \(|P_G|/d_G\equiv2\bmod3\). The \(G\)-prime is harmless. At the remaining \(H\)-prime the cyclic algebra \((LK/K,a)\) vanishes by reciprocity. Indeed \(w\) is in all the other local Kummer images, so \(a\) is a local norm there. In a field factor a nonzero local point must have nonzero trace, and for the split algebra all values are norms. The last prime is unramified in \(LK/K\) and \(v(a)=1\), forcing \(w\) to vanish locally. Its strict condition thus keeps the primary line and adds one dual dimension by Poitou–Tate. The new dual generator is exactly \([a]\), which is Kummer and nonzero by its fresh valuation.

Under the finiteness assumption the adjoint isogenies on the three-primary Sha groups have images of equal order and their two groups have square order by Cassels–Tate duality. Thus the ratio of the two kernel orders is a square. The dual kernel is zero and the primary kernel has order at most three, so the latter is zero too. This proves the Kummer condition on \(w\). A point on \(X_r(K)\) gives a rational point by the line joining it to its conjugate. If the point is rational there is nothing to prove. If the line lies on the cubic it is a rational line, and otherwise the residual intersection is rational.

## 5. Counting a missed class without assuming any distribution of class groups

Here is the elementary counting bound used in the proof. Fix \(c\ne0\) and consider cubic fields with discriminant \(cr\), \(R/2<r\le R\). Primality of \(r\) can be dropped in this upper bound. Suppose a list of distinct large primes with product \(Q_0=R^{o(1)}\) is given. At each \(q\) exclude a set \(\Omega_q\) of residues of integral binary cubic forms. Require that exclusion for the index form of every integral basis beginning with 1 of the fields being counted, meaning that its reduction must lie **outside** \(\Omega_q\). Write \(\rho_q=|\Omega_q|/q^4\). Then the field count is
\[
 \ll_c R\prod_{q\mid Q_0}(1-\rho_q)+R^{1-\delta}
 \tag{6}
\]
for some absolute \(\delta>0\), uniformly when \(Q_0\le R^{1/20}\).

### Basis count and the narrow part of the boxes

Project the Minkowski lattice of \(\mathcal O_F\) orthogonally to the complement of 1, using the usual real Euclidean embedding with each complex place represented by two coordinates. The resulting lattice of rank two has area comparable to \(\sqrt R\). Take a Gauss-reduced basis of projected lengths \(L\le T\), so \(LT\asymp\sqrt R\), and lift it to \(1,\omega,\tau\). Translation of a lift by an integer does not affect the index form
\[
 I(X,Y)=\det(1,X\omega+Y\tau,(X\omega+Y\tau)^2)
\]
in coordinates of this integral basis. It is an integral binary cubic. Its expression as the product of three pairwise differences of conjugates of \(X\omega+Y\tau\) divided by the embedding determinant shows that its four coefficients are bounded in modulus respectively by constants times
\[
 L^2/T,\qquad L,\qquad T,\qquad T^2/L.
 \tag{7}
\]
Here subtracting the projection onto 1 from each lifted vector leaves every difference unchanged. The equality \(\operatorname{disc} I=\operatorname{disc} F\) follows from the same formula. Each pairwise determinant of the three linear differences equals the embedding determinant up to sign. Their three squares give its sixth power, and scaling the cubic divides by the fourth power.

The field is recovered up to isomorphism from \(I\). The three zero lines correspond to the three unordered pairs of embeddings. Their slopes are distinct since the embedding determinant is nonzero. The permutation of the pairs is the original permutation action by taking the omitted label. In particular \(I\) is irreducible, its leading coefficient is nonzero, and \(L^2/T\gg1\). Thus the product of the four side lengths is \(O(R)\), allowing fixed additive constants in the lattice counts.

Group the fields dyadically by \(t=T/L\), with \(t\ge1\). In such a group the sides in (7) are comparable to
\[
 R^{1/4}t^{-3/2},\quad R^{1/4}t^{-1/2},\quad
 R^{1/4}t^{1/2},\quad R^{1/4}t^{3/2}.
\]
Use representatives of dyadic intervals for \(t\) here. Each field supplies \(\gg t\) different forms in one such box with fixed enlarged constants. Replace \(\tau\) by \(\tau+j\omega\) for \(0\le j\le T/L\). The lengths are still bounded as required and the second coefficient changes by \(3j\) times the nonzero leading coefficient. All these forms obey the specified local exclusions by hypothesis.

For \(t>R^{1/20}\) ignore the local data. The bound \(O(R/t)\) per group sums to \(O(R^{19/20})\). For smaller \(t\), the shortest side is \(\gg R^{7/40}\), well beyond \(Q_0\). Counting each residue tuple modulo \(Q_0\) in the box costs at most a constant times the volume divided by \(Q_0^4\). The Chinese remainder theorem gives the product of the allowed proportions. Divide by \(t\) and sum the resulting geometric series to obtain (6). This proof uses no equidistribution assertion for prime discriminants.

### The excluded residues have positive density

For \(q\) in the \(H\)-list use as \(\Omega_q\) all binary cubics irreducible over \(\mathbf F_q\). Their proportion is
\[
 \frac{(q-1)(q^3-q)}{3q^4}.
\]
For a nonramified prime this irreducibility for an index form means that Frobenius is a 3-cycle, by the embedding-pair description above reduced modulo \(q\). The discriminant of an irreducible cubic in odd characteristic is a nonzero square. For \(c/M\) a square, \(\operatorname{disc} F=cr\) therefore implies \(D\) is a square whenever this exclusion occurs. The prime was eligible and detected the class.

For \(q\) in the \(G\)-list restrict the same irreducible residue set further by
\[
 b_G^2\operatorname{disc} I/(c C)
       \text{ is a sixth power modulo }q .
 \tag{8}
\]
Here \(c/(-3M)\) is a square and \(-3\) is a square modulo \(q\). Thus the expression inside (8) is already a square on the irreducible set. Exactly one third of that set satisfies (8). Indeed \(I(X,Y)\mapsto u^{-1}I(uX,Y)\), for \(u\in\mathbf F_q^\times\), permutes the irreducible forms and scales their discriminants by \(u^2\). Consequently the nonzero square discriminants occur equally often, and the sixth powers have index three in the squares. Equation (8) is exactly (4) since \(\operatorname{disc} I=cr\).

For either list every \(\rho_q\) is at least \(1/12\) for large \(q\). A failure of injectivity in §4 gives a nonzero class missed by the corresponding list, hence a cubic field counted by (6). There are only finitely many choices of \(c\) in (3), and each such field gives at most one \(r\) for fixed \(c\). Therefore the number of \(r\) for which either injectivity fails is
\[
 \ll R(11/12)^J + R^{19/20}.
 \tag{9}
\]
The argument permits the lists to depend on \(R\), as long as they are common to the dyadic block and their product satisfies (6).

## 6. Prime values on average with growing congruences

This step adapts [conductor_three.md](../antecedents/conductor_three.md) §7. The needed analytic inputs are Propositions 3.1 and 4.6 of [Matthiesen, Teräväinen and Wang, *Quantitative asymptotics for polynomial patterns in the primes*, corrected version 3](https://arxiv.org/pdf/2405.12190v3), abbreviated MTW. The two shifts below have the same degree six, with distinct leading coefficients. They meet the degree restrictions in the corrected version. This argument does not use a conjecture on individual simultaneous prime values.

Take \(N=\lceil R^{1/6}\rceil\). Restrict \(h\) to
\[
 2N<h\le 3N\quad(M=5),\qquad
 N/20<h\le N/10\quad(M=13).
 \tag{10}
\]
For \(r\in(R/2,R]\) both \(P_i\) are positive in the first interval and negative in the second, uniformly of absolute size comparable to \(R\). For the first assertion use \(49^2\cdot5^3\cdot2^6>648^2\). For the second use \(49^2\cdot13^3/10^6<72^2/2\). The sign ensures that the absolute \(G\)-value, even after division by \(d_G\), is \(2\bmod3\), since \(P_G\equiv M\bmod3\) and \(d_G\equiv1\bmod3\).

We record the quantitative choice of sizes. In what follows \(s,K_1\) denote the bounded parameters of MTW Proposition 3.1 with two shifts of degree six. Put
\[
 w_*=\exp((\log N)^{1/20}),\qquad
 W_*=\prod_{p\le w_*}p .
\]
Write \(\mathcal L\) for the even Siegel model from MTW Definition 4.4, with value zero at 0. For \(u\ne0\) it is
\[
 \mathcal L(u)=\frac{W_*}{\varphi(W_*)}
 \mathbf 1_{(|u|,W_*)=1}
 (1-\xi(|u|)|u|^{\beta-1}).
\]
Here \(\xi=0\) if there is no exceptional character at this level, and otherwise it is the exceptional primitive real character of conductor \(q_0\le w_*\), with zero \(\beta\). Put \(q_0=1\) when \(\xi=0\). For lengths \(H=R^{1+o(1)}\), MTW Proposition 4.6 gives
\[
 \|\Lambda-\mathcal L\|_{U^j[H]}
 \ll \exp(-(\log R)^{\gamma})
 \tag{11}
\]
for some \(\gamma>0\) and every required fixed order \(j\) up to \(\max(s,2)\), decreasing \(\gamma\) if needed. Both the lower and upper restrictions on the level \(w_*\) in that proposition hold. The even \(\Lambda\) counts prime powers. The same level may be used across the entire block.

Choose \(0<\kappa<\min(\gamma/10,1/100)\), and \(J=\lfloor(\log R)^\kappa\rfloor\). Take \(J\) primes of each required list between 2000 and \(J^2\), avoiding the largest prime factor \(q'\) of \(q_0\) if present. Such lists exist for all sufficiently large \(R\) by the prime number theorem in the two fixed progressions. If \(q_0>1\) along an unbounded sequence of levels, then \(q'\to\infty\). Indeed the odd part of a primitive real conductor is squarefree and the power of two is bounded. Bounded prime factors would allow only finitely many conductors and thus a fixed gap to 1 for their real zeros. These lists are fixed for the block before any \(r\) is selected, and the omission of \(q'\) is permitted in (9).

Put
\[
 L_0=42M\prod_{q\in\mathcal H\cup\mathcal G}q^2,\qquad
 B=b_H^2 b_G^2 L_0 .
\]
In particular
\[
 B\le\exp(O(J\log J))\le\exp((\log R)^{2\kappa}).
 \tag{12}
\]
The product for (6) is small enough. For the \(r\)'s surviving (9), the local choices of §4, together with \(h\equiv1\bmod42M\), can all be recorded by finitely many possibilities
\[
 r=c_0+L_0 n,\qquad h=h_0+Bm,\qquad d_H,\ d_G,
 \tag{13}
\]
where \(1\le c_0\le L_0,\ 1\le h_0\le B\). The number of choices is at most \(L_0B\,2^{2J}\). Only consider patterns that are attainable and have the required exact divisibilities at the selected primes. Fix any one of these patterns. Write
\[
 \begin{aligned}
 F_i(n,m)&=\frac{P_i(h,r)}{d_i}
     = A_i(n+S_i(m))+a_i,\\
 A_i&=-b_i^2 L_0/d_i,\qquad
 a_i=(C h_0^6-b_i^2c_0)/d_i,\\
 S_i(m)&=-C\frac{(h_0+Bm)^6-h_0^6}{b_i^2 L_0}.
 \end{aligned}
 \tag{14}
\]
These coefficients are integral. All coefficients of \(S_i\) are bounded by a fixed constant times either leading coefficient in absolute value, since \(h_0\le B\) and the ratio of the leading coefficients is fixed. Both leading coefficients are \(O(B^5)\), which is smaller than the allowed small power of \(N\) in Proposition 3.1.

### A uniform comparison

Let \(I\) be the integers \(m\) in (10) through (13), so \(|I|\asymp N/B\) and \(I\subset[1,4N]\) for large \(N\). For the \(n\)'s in the dyadic block, with no primality requirement on \(r\) at this stage, we claim
\[
 \sum_n\left|\sum_{m\in I}
 \left(\Lambda(F_H)\Lambda(F_G)-
       \mathcal L(F_H)\mathcal L(F_G)\right)\right|
 \ll RN\exp(-(\log R)^{\gamma/2}).
 \tag{15}
\]
In this estimate and below the original \(\gamma\) in (11) may be slightly reduced before the choice of \(\kappa\), to absorb fixed multiplicative constants in exponents.

Telescope the difference and put the factor \(\Lambda-\mathcal L\) last in the corresponding application of MTW Proposition 3.1. Both orders work since the leading coefficients are distinct. Absorb the phase of the inner sum in the \(n\)-function and use the permitted \(m\)-weight \(\mathbf1_I\). Use full length \(4N\), even though \(I\) is shorter. We have \(|n|,|n+S_i(m)|=O(R)\) on the support, with a constant independent of the pattern. Thus each other function can be restricted to \([-C_1(4N)^6,C_1(4N)^6]\), for a fixed large \(C_1\) also covering the coefficient ratio bounds. Their sup norms are \(O(\log R)\), so divide by these bounds before applying the proposition.

For clarity, the normalized Gowers norm on this interval of \(x\mapsto(\Lambda-\mathcal L)(A_i x+a_i)\) is at most
\[
 B^{O_s(1)}(\log R)^{O_s(1)}\exp(-(\log R)^\gamma).
\]
To see this, use the unnormalized Gowers norm of the zero extension. The affine bijection onto the image progression identifies every cube on the support with a cube in the image, since any edge there has increment divisible by \(A_i\). This is equality of the unnormalized cube sums. The normalization ratio is \(O(B^{O_s(1)})\). On the image side split at zero, reflect the negative part and work inside \([1,H]\) with \(H=O(B^{O(1)}R)\), chosen at least \(R\). Restriction to a residue class costs at most 1 by the normalized Fourier expansion of its indicator. Restriction to a subinterval costs \(O(\log H)\) by the Fourier \(\ell^1\) bound for an interval in a cyclic group of size a sufficiently large fixed multiple of \(H\). The zero extensions have the same integer cube sums in this group. Multiplication by each linear phase preserves the \(U^s\) norm for \(s\ge2\), and for \(s=1\) first use \(U^2\) by Gowers–Cauchy–Schwarz on the group. These facts and (11) give the asserted estimate. Proposition 3.1 incurs only a fixed power of the leading coefficient and a fixed root of the saving. By (12) these losses and all log powers are absorbed by the weakening of the exponent in (15). The trivial \(1/N\) term there is negligible.

### A lower bound for the model

Fix now any prime \(r\) in the pattern. For \(p\le w_*\) let \(\rho_p\) count the residues of \(m\) for which \(F_H F_G=0\bmod p\). At each prime dividing \(B\) the stripped values are units, by our prescribed exact orders and residue conditions, and by inspection at \(2,3,7,M\). Outside \(B\) there are at most twelve roots. At 5 and 11 there are at most four roots by \(\gcd(6,p-1)=2\); if 5 divides \(B\) it was already covered. All larger primes exceed twelve. Here \(r>w_*\), so neither right side of the two sixth-power equations is zero. Therefore
\[
 \prod_{p\le w_*}(1-\rho_p/p)\gg(\log w_*)^{-12}.
 \tag{16}
\]
All constants can be taken independent of the pattern.

If an exceptional character occurs, impose \(\xi(|F_H|)=\xi(|F_G|)=-1\) modulo \(q_0\). Since the signs of both \(F_i\) are fixed on \(I\), this makes sense as a residue condition. After the unit conditions at the primes of \(q_0\), at least a fixed positive proportion of the remaining residues modulo \(q_0\) satisfy these two tests. Indeed fix all components except \(q'\). By the choice of the lists and the fact that \(q'\to\infty\), this prime does not divide \(B b_H b_G C(b_H^2-b_G^2) r\) for large \(R\). The two degree-six polynomials in \(m\) are then separable and coprime modulo \(q'\). At \(q'\) the exceptional character has a Legendre component. Expanding the indicators of the two desired signs and using the Weil bound on each polynomial and their product gives \(q'/4+O(\sqrt{q'})\) choices, after omitting the roots. The implicit constant is absolute. With no exceptional character there is no additional restriction.

For all other primes \(\le w_*\) use Bonferroni inclusion–exclusion through an odd order \(j_0\asymp(\log N)^{1/3}\). The counting error on the interval \(I\) is at most \(q_0(12w_*)^{j_0+O(1)}=N^{o(1)}\). The normalized main-term tail is bounded by the tail beyond \(j_0\) of the exponential series with argument \(\sum_{p\le w_*}\rho_p/p=O(\log\log N)\), smaller than any fixed inverse power of \(\log N\). Thus (16) gives at least
\[
 \gg (N/B)(\log w_*)^{-12}
\]
integers in \(I\) at which both model values are at least one. Elsewhere they are nonnegative.

Combining this with (15) excludes at most \(O(R\exp(-(\log R)^{\gamma/3}))\) bad shifts per pattern. Summing over all patterns still gives \(O(R\exp(-(\log R)^{\gamma/4}))\), by (12) and the choice of \(\kappa\). Higher prime powers may be discarded. For a fixed \(m\) each power of absolute value \(O(R)\) and each of the two equations determine at most two shifts. This costs \(O(N\sqrt R\log R)\) per pattern, negligible even after their sum. Coincident primes cannot occur outside the prescribed set, since the difference \(P_H-P_G\) has only the prime divisors \(2,3,5,r\). The absolute stripped values are \(\gg R/B\), so all controlled primes are avoided, and \(r\nmid P_i\) because \(0<h<r\) and \(r\nmid C\).

This proves the terminal condition of §4 outside the asserted exceptional set. Combining (9) and the analytic bound, decreasing the exponent once and summing dyadically proves §1. The exceptional primes cannot be identified by failure of a bounded search.

## 7. An individual inert example

Take \(r=191\), which is \(2\bmod7\) and \(2\bmod9\), hence \(w(r)=2\ne0\). Choose \(M=5,\ h=19\) in (1). In this case \(K'=\mathbf Q(\sqrt{-2865})\) has class number 32. This alone forces \(W=0\). Indeed \(W\) corresponds to classes on \(\mathbf F_3(\chi\alpha)\) unramified over \(K\) off 3 and zero at 3. Their restriction to the sign field \(K'\) is injective and unramified everywhere. Away from 3 this can be checked after passing to the common field \(KK'\), since the additional degree is at most two and restriction to a subgroup of inertia of index dividing two detects a nonzero cubic character. At 3 use \(K_v=\mathbf Q_3\) and local vanishing. Thus these classes inject into \(\operatorname{Hom}(\operatorname{Cl}(K'),\mathbf F_3)\). The Euler difference in §3 gives \(U=0\) also. There is no need for either auxiliary list.

The two terminal primes are \(14119564833461\) and \(14119644044981\). The second is \(2\bmod3\). The following code verifies both prime values by trial division, the cubic readings and the class number by the classical reduced positive definite binary quadratic forms of fundamental discriminant \(-11460\). This certifies the arithmetic of the individual specialization, retaining the elliptic finiteness hypothesis over \(\mathbf Q(\sqrt{955})\) for the point conclusion from this fiber.

```python
from math import gcd, isqrt

def prime(n):
    return n > 1 and all(n % p for p in range(2, isqrt(n)+1))

def class_number(D):
    count = 0
    for a in range(1, isqrt((-D)//3)+1):
        for b in range(-a, a+1):
            c, remainder = divmod(b*b-D, 4*a)
            if remainder or a > c or gcd(gcd(a,b),c) != 1:
                continue
            if b < 0 and (abs(b) == a or a == c):
                continue
            count += 1
    return count

r, M, h = 191, 5, 19
assert prime(r) and r % 7 == r % 9 == 2
assert class_number(-4*3*M*r) == 32
P, Q = (49**2 * M**3 * h**6 - b*b*r for b in (648, 72))
assert P == 14119564833461 and Q == 14119644044981
assert prime(P) and prime(Q) and Q % 3 == 2
def cubic_reading(p, modulus):
    return next(i for i in range(3)
                if p % modulus in (2**i, modulus-2**i))
assert (cubic_reading(P,7) + cubic_reading(P,9)) % 3 == 0
print("Verified the quadratic specialization arithmetic for r=191.")
```
