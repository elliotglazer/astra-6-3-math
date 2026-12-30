# Audit of the proposed μ level

Use Goucher 4997b0c, AtlasTerms, AtlasEntrance, Growth and AtlasLines. Write K=J₁₁, j=J₁ and μ=θ₄. A list of images below is indexed by the explicit inputs on its left.

## The obstruction

Let B=K∗j and A=B∗K. The critical point of B is 2, and B sends 2,4,μ to 4,μ,θ₅. Thus

    A(0)=B(K0)=4,       A(1)=B(K1)=μ,
    A(4)=A(B2)=B(K2)=Bμ=θ₅,
    A(μ)=A(B4)=B(K4)=Bθ₅>θ₅.

The strict inequality follows from Bμ=θ₅<m and μ<θ₅, even if Bθ₅ is saturated. In fact Bθ₅=B(K4)=K(j4)=m at the first crossing. Indeed j4=m−1 there and critical point zero implies K(m−1)=m.

For the first μ-link Q:μ→θ₅→c the proposed W=Q∗A sends 0 to 4 and 1 to θ₅, but

    W(θ₅)=Q(Aμ)=Q(Bθ₅)>Qθ₅=c.

Here the left equality uses Qμ=θ₅. For a general μ-link b→c the value W(b)=Q(Bθ₅) is saturated at the first crossing. There is no valid estimate on the image of an arbitrary current zero-line ending just below b. The error was using A(4) where A(μ) was required.

The independent actor T=(K∗K)∗K sends 0,1,μ,θ₅ to μ,θ₅,θ₆,θ₇. It does map L(0,8;1,μ) to L(μ,8;θ₅,θ₆). Multiplication by the θ₅-line of D links gives a μ-line with 8·2^D links. Neither this count nor T supplies the missing actor. The next proposed level via T would need T(θ₅)≤θ₆, also false.

## Verified alternative

At the first window use the root-four line from AtlasEntrance.entrance_actor applied to L(0,D;1,z), z≤θ₅. At the second use the θ₅-line obtained by mapping the same zero-line under P=((C∗a)∗K), where a=K∗K and C=a∗B. The identities of AtlasTerms and Growth give C critical at μ and sending μ,θ₅,θ₆ to θ₅,θ₆,θ₇. Therefore C∗a fixes 0,1 and maps 2,4,θ₅ to θ₅,θ₆,θ₇. Consequently P sends 0,1,θ₅ to θ₅,θ₆,θ₇.

The direct relay uses the actor U from AtlasEntrance.entrance_actor. It sends 0,1,θ₅ to 4,θ₅,θ₆. For a θ₅-link Q:θ₅→b→c with b≥θ₆, the row Q∗U sends 0,1,b to 4,b,Qθ₆≤c. Each resulting root-four link V:4→d→e with d≥θ₅ uses V∗K, which sends 0,1,d to 2,d,Vθ₅≤e. Both calculations use the image of the higher actor’s actual critical point. The final seed top is strictly below Pz≤θ₇<ν and can be funded directly with a reserved final root-four link.

## Stronger starting line from the hzyhhzy bridge

This step precedes all Goucher growth. Denote the hzyhhzy bridge rows by g,H,K₀ to separate K₀ from J₁₁. Write a=μ, a<b<c<u<ρ<θ₅. The bridge has g:(0,1,a)↦(1,a,b), H:(0,1,a)↦(a,b,c), K₀:(0,1,a,c)↦(a,b,u,ρ). A triple path consists of links v→w each owned by a row taking 0,1,v to 1,v,w. All paths below lie strictly below the cap. Two elementary consequences of LongLine suffice.

* Given a triple path p→q of length h and L(p,t;q,r) with p>1, enlarge gives a triple path p→r of length h·2^t. At each step append the image of the accumulated triples under the owner. Its critical point p ensures it fixes 0 and 1.
* Given L(0,l;1,p) and a triple p→q, transport the line by that triple's owner to get L(1,l;p,q), then multiply. Thus each triple applies f(l)=l·2^l to the zero-line length.

Map L(0,8;1,a) by H and enlarge the single g triple to get 256 triples a→c. Thus L(0,D;1,c) for D=f^[256] (8), retaining the initial 8 links to a. Mapping the tail by K₀ gives exactly L(a,D−8;u,ρ) as in bridgeLine. Independently, map the original 8-line by K₀ and use the same enlargement to obtain 256 triples a→u. This gives L(0,D;1,u).

Traverse the D−8 links from u to ρ. At x keep both a triple path u→x (empty initially) and an exact line L(0,l;1,x), l initially D. For the next owner R:a→x→y, the row R∗g takes 0,1,x to 1,x,R(b). The row R∗K₀ takes 0,1,x to x,R(b),R(u). Here x<R(b)<R(u)≤R(x)=y, since a<b<u≤x and y is live. Transport the current zero-line by R∗K₀, obtaining L(x,l;R(b),R(u)). Enlarge the single triple x→R(b) along this line to get 2^l triples x→R(u). The R-image of the stored path u→x continues exactly from R(u) to y. Append both pieces to the old path to restore u→y. Apply the second observation to the two new pieces. The zero-line now ends at y, with length at least F(l)=f^[2^l] (l).

Consequently the final root-zero line ends at ρ and has length at least F^[D−8] (D). F is nondecreasing on positive inputs by monotonicity and inflation of f. One can use the exact final length in both later maps, or truncate the line to the stated lower bound and retain an endpoint ≤ρ. This argument requires no insertion or headroom theorem.

## Strongest clean version of the preceding hzyhhzy improvement

Replace the preceding traversal by the following induction. It gives exact lengths. For variable a>1, a<b<u, assume rows g:(0,1,a)↦(1,a,b), K₀:(0,1,a)↦(a,b,u), L(0,l;1,a) and L(a,n;u,v). Define f(l)=l·2^l and F(l)=f^[2^l] (l). Then

    L(0,F^[2^n] (l);1,v).

For n=0, transport the zero-line by K₀. This gives L(a,l;b,u). Enlarge the g triple along it to obtain 2^l triples a→u. Applying the second observation above gives length F(l), exactly as claimed.

For n+1, split off the last link with owner R:a→x→v. The prefix L(a,n;u,x) gives by induction a zero-line from 1 to x of length l′=F^[2^n] (l). Transport the entire *prefix* by R. This gives L(x,n;R(u),v). Since R fixes 0 and 1, the rows R∗g and R∗K₀ have precisely the required maps for the new parameters x,R(b),R(u), which are strictly ordered since a<b<u≤x and R(x)=v<m. The second application of the induction hypothesis gives the zero-line to v of length F^[2^n] (l′)=F^[2^(n+1)] (l). This reasoning transports the auxiliary rows as well as the line, with no estimate on K₀(v) or g(v).

Apply the lemma to the hzyhhzy bridge with a=μ, l=8, u the bridge point and n=D−8 as above. This gives the exact initial length

    D_new = F^[2^(D−8)] (8)

ending at ρ<θ₅. Use D_new and z=ρ in both of the direct θ₅ relay's starting lines above. This replaces the original D everywhere in the Goucher numerical schedule. The unjustified attempt to make each μ-link into a fresh full grid iteration is unnecessary for this conclusion.
