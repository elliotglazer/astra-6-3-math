# Two nested relays using only Goucher’s actors

Paper derivation at apgoucher/q5_bounds 4997b0c. Use the notation of AtlasTerms, K=J11, μ=θ₄, ν=J9(3). Assume a period of at least 32 at order m. All maps, lines and grids are at m. Use (P∗Q)(Px)=P(Qx), signature(P∗Q)=P(signature Q), and strict increase below a live upper image throughout.

## The initial and outer lines

Lift.liftRows (a130, a134) gives J13(0)=1 and J13(4)=μ. AtlasProducts.v13_2 at order 9 gives 496 of valuation 4, so act_from_low gives J13(1)=4. Map the length-two root-zero line 1→2→4 (owners 1 and 3 in AtlasEntrance.short_initial_line) by J13 to get L(1,2;4,μ). Multiplication gives L(0,8;1,μ).

Scale.scaleActor uses π=K∗J2 with signature 4 and 4→μ→θ₅. Hence π∗J13 sends 0,1,μ to 1,μ,θ₅. Map the eight-link line by it and multiply to obtain L(0,2048;1,θ₅).

The AtlasTerms actor a=K∗K fixes 0,1 and sends 2,4,μ to μ,θ₅,θ₆. Hence a∗K sends 0,1,μ to μ,θ₅,θ₆. Mapping the eight-link line gives L(μ,8;θ₅,θ₆). Use π as the one root-four link μ→θ₅ and multiply_tail to get L(4,255;θ₅,θ₆). Alternatively map L(0,2048;1,θ₅) by f from AtlasEntrance.entrance_actor to get L(4,2048;θ₅,θ₆).

For the next stage, c=a∗b has signature μ and sends μ,θ₅,θ₆ to θ₅,θ₆,θ₇. See c4,c5 in AtlasTerms.termData and c6 in Growth.lineTransport. Therefore D=c∗a fixes 0,1 and sends 2,4,θ₅ to θ₅,θ₆,θ₇. Thus D∗K sends 0,1,θ₅ to θ₅,θ₆,θ₇. Map the 2048-link root-zero line to obtain L(θ₅,2048;θ₆,θ₇). Crucially θ₇<ν by Atlas.upperWindowData.c_nu.

## Relay

For either initial root-four line consume the first 16 links to obtain the usual grid with last index 65535. Namely use the root-two link 4→θ₅ in AtlasEntrance.entrance_line, multiply_tail and Grid.gridOfLine. The grid top is strictly below the sixteenth endpoint.

On each remaining root-four link Q sending 4→b→b' with b≥θ₅, E=Q∗K sends 0→2, 1→b and b→Qθ₅≤b'. For an incoming GridSeed x with last index N≥65535 and top < b, GridLine.lowLine at N−1 gives L(0,t;1,z), t>x(N−1), z≤x(N)<b. Its E-image is L(2,t;b,Ez), where Ez<Eb≤b'<m. Since μ<b, gridOfLine gives a grid of last index t and top < b'. No strict inequality θ₅<b is required.

For each outer root-θ₅ link Y sending θ₅→B→B', B≥θ₆, use Y∗f. It sends 0→4, 1→B, B→Yθ₆≤B'. The same lowLine extraction gives L(4,t;B,z') with z'<B' and t>x(N−1)≥N−1. Retain the original grid and use the preceding root-four relay t times along this line. Thus each outer link funds at least N inner relays, with the resulting grid top < B'. If using just one bootstrap, the actor (c∗e)∗K also maps 0,1,θ₆ to 4,θ₆,θ₇ by AtlasTerms.

## Numerical accounting

For a grid with N≥65535 use I=floor((N−147)/4), J=130+3I. Select σ(0)=0, σ(1)=1 and σ(i)=i+I for i≥2. Grid.select plus interpolation at σ(j),σ(k) gives a GridSeed y ending at N−I. Then y(124)>I and J+17≤N−I. Diagonal.level_lt and Cantor.level_eq yield fastEpsilon(i)<y(J) for all i≤I. GridLine.gap at 256 gives 2^257≤y(259)<y(J). Let L(N) be the maximum of 2^257 and 1+max of those fastEpsilon values. Then L(N)≤y(J)≤x(N−1). Every ordinary relay therefore boosts the index to at least F(N)=max(N,L(N)+1). F is nondecreasing by the finite maximum convention.

Start n=65535. For initial length 255 or 2048, iterate F respectively 239 or 2032 times. Put G(n)=F^[n] (n). For the first 2047 outer links iterate G. For the last outer link run n−1 ordinary inner relays (using this last incoming numerical lower bound n), reserving one root-four link. Unused links can be discarded. With the resulting lower bound h use the selected grid above at actual N≥h, paying bill(L(h))≤y(J+16) by GridCost.price16. Extract lowLine at J+16 and use the reserved root-four link to transport it and form the final grid. Its last index exceeds bill(L(h)) and its top is below θ₇<ν. Apply Growth.diagramOfGrid directly. This replaces the fundedDiagram input to the generalized budget argument. No use of liftLowLine is needed. The projected cap R(θ₇) follows as in the earlier projection note.

## Optional stronger outer count

The actor b=K∗J1 sends 2,4,μ to 4,μ,θ₅. Thus b∗K sends 0,1,4 to 4,μ,θ₅ and maps the length-two line to L(4,2;μ,θ₅). Start with one triple 4→μ, meaning a row sending 0,1,4 to 1,4,μ (J13). For each of those two root-four links append the image of the accumulated triples under the owner, which fixes 0 and 1 and moves 4 to the previous endpoint. This doubles their number twice, giving four triples from 4 to θ₅. Each triple x→y maps a current length-u root-zero line 1→x into a length-u root-one line x→y, hence multiplication updates u to u·2^u. Starting at u=2 this gives L(0,A;1,θ₅) for A=(u↦u·2^u)^[4] (2). Substitute A for 2048 in both lines and the schedule. The same conclusion with A=(u↦u·2^u)^[256] (8) follows from the external hzyhhzy line ending strictly below θ₅, replacing exact endpoint equalities by upper bounds and starting outer relays at θ₆. No third layer above θ₇ is claimed.
