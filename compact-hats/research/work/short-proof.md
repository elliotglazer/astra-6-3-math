Improved proof: strengthen rank lemma to finitely many relations D_l,
common substitutions, cutoff, small S⊂I (<|I| for infinite I and S=I
for finite I), and u need only be compatible with x|S (not necessarily
u⊂x). In the normalized proof use b>=d throughout. Enumerate by
(l,v,a), process all p per triple. The conclusion per stage assumes only
u|B⊂x and u misses B+\B: e may be unrelated to x but every width d
pattern is realizable by strength d of the pre-stage substitution. Therefore
final S=B_final works. Reductions unaffected since use indexed pattern
families and keep S. No need main descent decisions or countable base.

Rigidity by induction on |I| alone, arbitrary J. If I finite average.
Apply rank lemma with empty product to D_r(x,v) when P_x≥r on v
(r∈V). For retained x,y and x' agreeing on S, u=x' on supp Q_y
compatible with x|S. With r=P_x(y), get P_{x''}(y)≥r, x'' extends u,
so Q_y(x')≥r. Average off S to R_y. Let H input bits of X used by S.
Fix other inputs t. Reduced inequality P_{φ(z,t)}(ψ(w))≤R_{ψ(w)}(φ_S(z))
centered and all arities finite. Smaller |H| ⇒ equality. Thus for any
z and t,t' P_{φ(z,t)}=P_{φ(z,t')} on Y* hence on all Y by 2d-wise.
Write L_z for common. For any y original average t to get
L_z(y)≤E_t Q_y(φ(z,t))=:U_y(z) centered over H; apply induction again,
equality. Thus Q_y∘φ constant in t at every z and y by pointwise
inequality plus equality of finite average. Consequently #Q_y∘φ is
≤|H| for H infinite, finite if H finite (finite alphabet, finite bits).
2d-wise preserves pairwise distances, so same bound on #Q_y. Union
of all original Q supports <|I|. Fix all other x bits and apply induction
a third time, done.

