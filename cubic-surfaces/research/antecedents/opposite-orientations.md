> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Opposite orientations on a single fixed slope
29 December. See e8-parity §§172–173, arithmetic_actuator §54, quartic_centralizer §171 and multiscale_norm §27. Arithmetic preconditions need a simultaneous proof. In particular, any argument with no logical use of a hypothetically negative input needs special scrutiny.

## Point-side setup

Take Y=X^N of order three, H of order three, HXH⁻¹=XY. Assume an X-linear splitting s over B by a shallow I=X, F=1 with f invertible, and Hs(q)=s(Hq)+a(q), a:B/tB→T, t=X−1. Write z=(1,1), b=(0,t^ℓ) after normalizing both projections. Put s₀=N−ℓ. Then λz=t^N αz+t^{s₀}δb, λb=t^N α₋b, where δ is a unit by opposite leading signs. Both diagonal H−1 actions gain N−1 digits, off-diagonal gains at least s₀−1, and (H−1)²B⊂t^{N−1}B using the filtration by the minus line.


## Two auxiliary sites

Use multiscale_norm §27.2–4. At I=X^D H, F=H prescribe c₀=β(T,κ_F T)≠0 by a symmetric invertible lower-left block taking nonzero value on the chosen T. At the mate I=X^D H^{-1}, F=H, c₀ changes sign. At I=X^D alone take the first shape of §27.2. For s₀≤D the two tests kill a(b); then the single minus line gives a high predecessor λb/t with zero a and high H correction. It is primitive in B since divisibility by λ would imply b∈tB.

For s₀>D and a(b)≠0 adjust z by b so a(z)=0. Then P=λz/t∈t^{s₀−1} B and the corrections
\[
  Z_X=z,\qquad Z_H=t^{-1}(([1+N]_X)^{-1}H z-z)\in t^{s₀-2}B
\]
are in ker a. They give (gP−P)/λ on generators; ker a is stable since H≡1 mod t. The X-split section is equivariant there. Hence P gives a genuine Kummer descent and is detected by restriction to the upper field by saturation.


## A global obstacle to the latest boundary test

At s₀=D+1, r(t^D b)=−a(b) at I=X^D H, so P=t^D δ b has a κ_F T term in its local Kummer reading. The length-D dual scalar Ω(X)=ψ, Ω(H)=0 sees the first jet there. But at a compensating I=XH^i, deck F=1, old 1+λf, it sees the Dth predecessor P_D=λz/t^D=t δ b modulo high terms. Here r(tb)=−i a(b). Both terms appear with the same weights as the old scalar κ(T) cup hT identity, which forces Σ h(I) β(T,κ_F T)=0 if old supports are split. Thus the hoped-for nonzero Ω test risks automatic cancellation. multiscale_norm noticed the same issue for I=XH. This is an unresolved argument, not a termination proof.
