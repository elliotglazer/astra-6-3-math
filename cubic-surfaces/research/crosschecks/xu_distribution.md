> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 16607–16771*

## 236. Checks on the fixed-curve route independent of §235

These are checks of some geometric steps in
[family_geometric](../antecedents/family_geometric.md) §§61,67–69,71.
They use that note's stated geometric constructions.
They do not assert verification of the arithmetic
specializations, the signed rank argument or its two
external inputs.

### Pair space at a general secant

On the ordinary locus write \(r=G_y(x)\),
\(s=G_x(y)\), with \(G_y\) denoting derivative at
\(y\). Put \(z=sy-rx\). On the line spanned by \(y,z\)
the cubic is
\[
 G(Ay+Bz)=-r^2 A B(A+s B).
\]
Indeed the two linear coordinates in the original
basis are \(A+sB,-rB\), and
\(G(U y+V x)=UV(rU+sV)\). Thus the unnormalized
third-vector at the pair \(y,z\) is \(r^3x\) up to
a fixed sign. Scaling \(z\) introduces the square
of the scaling constant. Since the character \(H\)
detects the kernel of \(S\), this gives precisely
the quadratic extension by \(\sqrt r\) over
geometric output constants. Passing from vector
to projective \(y\) divides by a square.

For the primitivity test on the smooth cyclic quartic,
the invariants in integral second cohomology under
the order-two deck operation are exactly pullbacks
of integral classes on the intermediate double
plane. Rational invariants follow by transfer.
They have type \((1,1)\), and irregularity zero
makes the corresponding invariant line bundle
unique. Rescaling its linearization and then, if
necessary, changing its sign makes the stabilizer
action trivial on the sole connected branch curve.
Descent follows locally by taking an invariant frame
near the branch and by étale descent off it. Thus
the invariant lattice is primitive. The old lattice
is a summand inside it by blowup. In particular the
surjectivity from second homotopy to the seven fibre
circles is integral, as required even for an input
branch extension with a quadratic subfield.

### The codimension and transverse-disk tests

For the ordered sum in §67.1 the critical subset
has dimension at most \(md-m+g-1\). Its intersection
with any fibre has codimension at least
\(m-2g+1\) there. Taking \(m\ge 2g+2\) suffices
for the stated codimension-three estimate on the
critical set. One may increase it separately for
the diagonal argument. For any analytic test disk
the pulled-back total dimension is \(n+1\) by
flatness, where \(n=md-g\). The equations defining
the pullback have expected codimension even for a
disk contained in the bad-value locus. The shifted
vanishing-cycle perverse object is therefore the
ordinary vanishing cycles shifted by \(n\), supported
in dimension at most \(n-3\). It contributes no
ordinary degrees below three. The nearby triangle
gives the required isomorphism in first cohomology;
no fundamental-group exactness for the singular
proper morphism is invoked here.

For a resolved early vector block in §68.5 the
argument on the exceptional scheme \(T\) only
needs generation at the generic points of all
its reduced components and at the support of the
attachment scheme \(D\). In detail write
\(\mathcal O_T^m\to\mathcal E|_T\) for the map
from variations of the other input's invariant
tangent frame. That frame exists before restricting
to \(T\), hence acts on the full exceptional scheme.
The cokernel is zero-dimensional by Nakayama.
The image has zero first cohomology by
\(H^1(\mathcal O_T)=0\) and vanishing in degree
two on a curve. This proves \(H^1(\mathcal E|_T)=0\);
surjectivity to \(D\) follows by first lifting
coefficients of the frame using
\(H^0(\mathcal O_T)\to H^0(\mathcal O_D)\).
The latter surjectivity uses the **total** special
fibre of a rational test surface, including the
multiplicities of exceptional components. Thus
treating only reduced fibres is unnecessary.
At a final diagonal hit the normalization of the
nodal cubic has normal degree \(3-2=1\); at a
final surface-line hit the normal degree is
\(1-2=-1\). Both give zero first cohomology. The
main component supplies the matching value in
the latter case, where global generation by
exceptional sections alone cannot be assumed.

### Arithmetic pointing through the two parameters

There are two distinct issues in §§69.3–5.
First, a homomorphism of geometric fundamental
groups after descent to the smooth old map space
determines only a geometric cover. In the quotient
by the geometric kernel the image of the connected
equal-sheet parameter gives an actual splitting:
its projection to the arithmetic group is onto,
and an element in its kernel lifts from the
geometric fundamental group of that parameter,
which acts trivially by the geometric pointing.
Thus a rational point on the equal-sheet parameter
is unnecessary. The identity lift on the connected
equal-tail family fixes the remaining translation
in (154), including the inertia action. Over
the auxiliary generic field the kernel defining
the old quotient is invariant over the old field
itself because the auxiliary field is purely
transcendental. These facts also explain why
normalizing by global **constant** torus
translations as in §71 is compatible with
varying the starting lifts in §68.1. Those
translations act on the full torsor of frames
over the label field. One need not solve an
isogeny equation for a rational antecedent of a
specified frame.

Second, on the formal two-parameter chart the
root changes for the coefficient locus can be
made independently of the transversal parameter
\(s\) of a missing divisor. If the nonzero
pullback of the good-open equation before (155)
has first coefficient \(c_{j_0}(z)\) at \(u^{j_0}\),
put \(d=\operatorname{ord}_z c_{j_0}\).
After \(u=z^M v\) and division by
\(z^{M j_0+d}v^{j_0}\), the leading coefficient
is a unit and each further term is divisible
by \(z^{M-d}\) for \(M>d\). The calculation
persists after adjoining roots. On the complete
regular three-parameter base purity therefore
applies after checking the two tame coordinate
divisors and using properness at the generic
point of the remaining \(s\)-divisor. Restrict
first to \(v=0,s\ne0\). Equality (154) extends
over \(z=0\) there by uniqueness of finite
normal extension. The injection of the old
quotient into the coefficient group remains
injective at that specialization since these
are finite étale groups on the strict local
coefficient disk. An inertia character into
the old quotient with zero pushout is zero.
This is the needed implication for the old
cover even though that cover itself was never
assumed étale over a proper old compactification.

Finally the distinguished étale sheet at the split
map uses a lift varying in **all** coefficient
directions, supplied by the polynomial equal-sheet
family on the base line. A single general trait can
verify geometric triviality on the matching space
only after this existence of a sheet is known:
the étale part embeds into the root-changed trait
specialization, whereas a sheet ramified in some
other direction need not survive before changing
roots. The full-direction pointing and this
geometric triviality together give descent by
uniqueness along the connected matching parameter.
