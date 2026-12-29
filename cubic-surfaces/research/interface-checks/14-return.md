# Return from the two Selmer bounds to a cubic point

**Reviewed assembly.** SHA-256 **b6e97998924b554ed69f6d3f9883384ed989e177dad0d63dea098a87bff3241f**.

**Scope and verdict.** I checked the implication through §§9.5–11.4 from the common final twist, (39) and the prescribed local conditions to a point on the original surface. I checked the local conditions at the types of primes used, both maps on Tate–Shafarevich groups, the norm fibre, the pairing argument and the evaluation and transfer of signed cycles. The implication holds. I found no required correction. The proof needs neither a rational point on the final twist of the second curve nor a global extension of the evaluation morphism to the compactification.

## The norm fibre and its actual Kummer class

Use $C,Y$ for the final twists over $k$ and $\pi:Y\to D$. The quotient and $p$ are unchanged. Since $\pi_*\pi^*=[3]$, any nonzero geometric kernel of $\pi^*$ contains a class of order three. Its connected étale cyclic cover of $D$ becomes trivial on $Y$, since the pulled back line is trivial and a geometric constant adjusts a cube trivialization. This factors $\pi$ through an étale cover of its own degree, contradicting ramification. Characteristic zero excludes infinitesimal kernels. Duality of norm and pullback now gives connected $B=\ker\pi_*$ and $A=J(Y)/\pi^*J(D)=B^\vee$. If $i:B\to J(Y)$ is inclusion and $\delta_Y$ the principal polarization, the quotient is $i^\vee\delta_Y$ under this identification. Thus $\psi=i^\vee\delta_Y i$ is a polarization with kernel $\pi^*J(D)[3]$.

The fibre of the norm on $\operatorname{Pic}^1(Y)$ over $[p]$ is a $B$-torsor. Take a geometric ramification point $P_1$ over $Q_1$ and choose $3q_1=[Q_1-p]$ on $J(D)$. In additive notation put $R=[P_1]-\pi^*q_1$. Then
$$
\pi_*R=[p],\qquad
3R=\pi^*[Q_1]-\pi^*[Q_1-p]=\pi^*[p].
$$
The second equality uses total ramification. For $\sigma\in G_k$, $z_\sigma=\sigma R-R$ belongs to $B$, is killed by three and is deck fixed, hence belongs to $B[\lambda_B]$. Its class in $H^1(k,B)$ is $\xi_p$. The projection $\psi z_\sigma$ is the branch difference modulo pullbacks, exactly $\eta_Y(\sigma)$ in $T\subset A$. The uncorrected difference upstairs generally has nonzero norm. This calculation explains why $\eta_Y$ tests $\psi_*\xi_p$ in $H^1(k,A)$ and why $\xi_p$ itself is three-torsion. On $C$ a branch point represents the degree-one Picard torsor by displacement, and three times that point is a fibre class of the map to the line.

Here the local tests are over $k$. At the initial exceptional places the final scalar is a local cube, retaining local points and $P$ above $p$. At a newly ramified prime the fixed upper branch gives a point on each twist, since deck rotation fixes branch points. In §11.2 the first fixed label has zero translation, so the corresponding third is fixed also by the upper Frobenius. The primes avoid ramification of the original division data. In §11.3 the upper action has no fixed vector on $U$, so the map $F_{\rm upper}-1$ on $U$ is invertible and any Frobenius displacement of a third can be removed. At a split place this works in both completions. The corrected class above then gives norm $[p]$ locally. In the first row of the table for $C$ the two-cycle supplies fixed labels after squaring. No fixed label downstairs is required.

On the remaining good unramified twists the point bound applies uniformly, since the geometric curves are fixed and small residue fields were excluded. The good norm morphism still has smooth connected kernel after unramified twisting, as can be checked after the unramified splitting extension. Lang on the residue fibre and smooth lifting give surjectivity on local Jacobians. Thus a local degree-one point can have its norm corrected by a degree-zero class. Later scalar choices preserve previous ramified conditions by local cubeness. Consequently both torsors are everywhere locally trivial on the same final twists.

## The map on Tate–Shafarevich groups

Write $X_3(P)=\operatorname{Sha}(P/k)[3^\infty]$. For an isogeny $f:P\to Q$, the global and local Kummer sequences give
$$
0\longrightarrow Q(k)/fP(k)\longrightarrow\operatorname{Sel}_f(P/k)
\longrightarrow\ker\bigl(\operatorname{Sha}(P/k)\to\operatorname{Sha}(Q/k)\bigr)
\longrightarrow0 .
$$
Indeed every global kernel element lifts to cohomology of $P[f]$, and every such lift satisfies the local conditions precisely when the original element vanishes locally. Hence (39) gives injectivity of $\psi_*:X_3(B)\to X_3(A)$ and bounds the $\varphi_*$-kernel on $X_3(A)$ and the $\lambda_*$-kernel on $X_3(J(C))$ by three in order.

Input A is used on these individual abelian varieties. Finiteness removes the divisible kernels of Cassels–Tate duality, so $X_3(B)$ and $X_3(A)$ are perfectly dual and have equal order. This proves that the specific injection $\psi_*$ is an isomorphism. Via $\varphi\psi=\lambda_B$ it carries the $\lambda_B$-kernel onto the $\varphi$-kernel. The argument does not require $\psi$ to be principal. [Milne, Arithmetic Duality Theorems, I.6.10(a) and I.6.13(a)](https://www.jmilne.org/math/Books/ADTnot.pdf#page=87).

Pair by the principal polarization on $J(C)$ and by $\psi$ on $B$. Both forms are perfect on the finite three-primary groups. Each polarization comes from an invariant geometric Néron–Severi class, so antisymmetry holds also for the restricted polarization and gives alternation at three. [Poonen and Stoll, Corollary 6](https://math.mit.edu/~poonen/papers/sha.pdf). This avoids the stronger general alternation assertion discussed in [Milne’s correction to p. 82](https://www.jmilne.org/math/Books/add/ADT2006.pdf#page=3). Conjugation preserves these forms because the polarizations descend, the local invariants are preserved under transport of fields, and the places are permuted. The inverse of deck rotation is its polarization adjoint, so $l=\rho-\rho^{-1}$ is skew-adjoint by functoriality. Also $cl=-lc$ and $l^2=-3$.

An independent check of the finite-group step is short. On either group $H$ the two $c$-signs are orthogonal and have perfect alternating restrictions. Each has square order. The maps $l_+:H^+\to H^-$ and $l_-:H^-\to H^+$ are negative adjoints, hence their images have the same order by finite duality. Consequently
$$
 |H[l]|=\frac{|H^+|\,|H^-|}{|\operatorname{im} l_+|^2}
$$
is a square. Its upper bound three forces trivial kernel. Since $l$ is nilpotent on this finite three-group, $H=0$. Thus the two locally trivial three-torsion classes vanish.

## Divisors, twisting and degree

A rational degree-one Picard class has obstruction in $\operatorname{Br}(k)$ to descending its line bundle. At each completion a point on the curve splits the scalar Brauer pullback, killing the obstruction there. Global Brauer injectivity gives the descended line bundle. A rational section at the generic point gives a signed degree-one divisor. This applies separately to $C$ and $Y$.

The free point of §8.4 lies over a tuple of distinct entries in the actual map chart. The projective bundle projects equivariantly and the blowups at fixed points leave the free orbit untouched. Thus §9.2 gives a nonempty invariant open on the untwisted $Y$ where all entries are actual maps. In taking this open §9.5 has already completed the use of (25). Ordering the entries and dividing by the stabilizer of one index gives the finite étale incidence of degree $N$, even if some underlying evaluations agree.

Over a splitting field for the common scalar torsor the descent action rotates the input by $z$ and the selected map by $h\mapsto h\circ z^{-1}$. The identity $(h\circ z^{-1})(zx)=h(x)$ descends evaluation to the unchanged $X$. The simultaneous twist of the product is the product of the twists, as checked over the torsor. The incidence retains its degree by descent. The open remains geometrically nonempty with finite complement on $Y$, even if the marked point fails to descend after twisting.

To move the signed divisor on $Y$, take an affine neighborhood of the finite complement by choosing a hyperplane missing it. For each excluded closed point choose a function of order one there and order zero at the others by the Chinese remainder theorem modulo its squared maximal ideal and the other maximal ideals. Multiplying these functions to exponents opposite to the unwanted coefficients gives the desired principal adjustment. Norm as a divisor class is unchanged. All of $C$ is allowed.

For a pair of closed points of degrees $d_1,d_2$, their product has degree $d_1d_2$ by the dimension of the tensor product of residue fields, including when the fields intersect. Pullback multiplies this by $N$. Evaluation preserves the degree upon weighting each image by its residue extension degree. Only the finite support is pushed, so properness of the entire open evaluation map is unnecessary. By additivity the result is a cycle of degree $N$ over $k$. Pushforward to $F$ gives $N[k:F]$, prime to three by §8.4 and the field choices including §10.4. After combining equal image points, at least one support degree remains prime to three. Its residue field supplies the finite extension and its homogeneous coordinates the nonzero cubic solution required by input B.

This review accepts inputs A and B as stated and the preceding constructions of the curves, image (29) and permutation parameters. It checks the return from (39) and the local hypotheses. It does not independently prove all prime prescriptions or the earlier geometric monodromy assertions.
