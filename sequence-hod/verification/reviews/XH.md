# Preservation and the rank comparisons

## XH01. Scope

This is a cross-check of the hypotheses and conclusions in the current paper, begun on 24 December 2026 at 03:43:30 UTC. I read the statements and their uses in the introduction, G-criteria through G-rank, F:bounded through F:short, Htransfer and Hreversal, the assembly proofs and J:projection. The [main preservation review](RH.md) and the [higher embedding review](RH2.md) give the detailed checks within G. Here I use the paper's intermediate model, ground, arithmetic, presentation and spectrum theorems as stated. This is a further mathematical check within the team, including a check by the author of H of its connections to other sections.

The following SHA-256 digests identify the TeX inputs reviewed.

| Part | SHA-256 |
| --- | --- |
| Intro | b87b12f7d227c25e7af606315cb0edd9937c5ba85dffa199d1be609ab62e4fa5 |
| G | 17aa6dbe1aff6ff1e223403800c3d98ceaca793298af5121fcdebdf4625d6ec4 |
| F | 25b92266de2bfed43ba082306557a30d583eb11df756cc1307a21aafebac744d |
| H | 9cdb64bc78386942cb57a2ceb5167fbd24a8084da34ec7134cc4aebe4b0a0194 |
| Assembly | b97b90494ee01331873912dab65349c826582d939d753273424a00ac6f699907 |
| J | e64f5aa1937a97e26f0902f8e906ffc166f7375f57cdfd9cd00df46da2c92416 |

## XH02. Quantifiers in G-criteria

Fix the first-order cardinal property and let $C$ denote its unbounded occurrence. Given an ordinal bound, (C1) at a larger instance supplies a measurable above the bound, also in the limit case. For (C2) take a set order of ground size $m$. To transfer $C$ either way, select the instance above both $m$ and the requested bound. The order satisfies the $m^+$ chain condition in the infinite case. Cardinals above $m$ survive, and a ground bijection witnessing noncardinality is still a bijection. The downward test thus has a ground cardinal as argument. A finite order gives only the trivial extension. These arguments compare choice models.

For (C3) one protects an actual rank, including the data for interpreting the chosen system. In each application of G-prepare choose a fresh delay above $\rho$, $|V_\rho|$ and any further prescribed bound in that ground. The closure of the heads and capture of sets in heads protect this rank, by induction using the old enumerations of the lower ranks. The first iteration gives GCH at every surviving cardinal above its delay. The second can therefore start beyond all arithmetic exceptions, keeping the consecutive successor sites in the range of the required power equations. It codes all ordinal sets of the extension arbitrarily high. The proof of composition in G-progressive supplies the forcing interpretation through both stages, including the ground predicates. The consistency convention in the introduction uses the resulting forced instances for each finite proof. G-local alone gives (C3$^-$) from local definability and upward preservation of $C$ by arbitrary set forcing. Its additional preparation hypothesis is needed for the arithmetic conclusion.

## XH03. Cases to which the criteria apply

G-small and G-prepare give (C1)–(C3) for measurability, Woodinness, strongness and supercompactness. In particular, when a new predicate on $V_\delta$ is given at a Woodin, its entire signed table of head antichains can be chosen in the old universe. Choose one critical point for that predicate before choosing any requested height. At arbitrarily large closed cuts the antichains for the names in the cut are already maximal there. All names for one value give the same sign by the truth lemma. Agreement on the signed table and the common head generic include each sign class in its image. Disjointness of the images then gives equality on the rank. The bounded system and its critical tests survive the remaining forcing. For strongness the point is prescribed, with a separate system allowed for each height. Neither argument requires simultaneous generics for a class of lifts.

G-extendible includes both directions of (C2) for ordinary extendibility and for each fixed positive degree of correctness. Upward transfer uses the actual extended ranks at the inaccessible cuts, preservation of correctness at the image of the critical point and the bound on the directed image tails. For descent, the common low parameter $(\Delta,\mathcal P(\Delta)^W)$ identifies the ground ranks. The translated correctness tests and approximation of the restricted graph give a witness in the ground at each requested height. The common delays in G-VP are independent of the external degree. Its application is schematic.

G-rank gives (C1) and (C3) for the three rank embedding properties. The thread construction can choose a new critical point beyond the condition and prescribed bound. This gives unbounded occurrence. The argument does not supply (C2). Neither that result nor (C1$'$) alone licenses applying F:general or J:projection. I found no such inference in the stated comparisons.

## XH04. The two uses of F:bounded

For the upward use, strengthen once to decide a nonzero rank $\alpha$ while forcing dependent choice. Protect the recoding, action, normal filter, the size computations through $\mu^+$, the invariant pool of names, all tree and branch tests, the rank-name hierarchy up to $\alpha$, and the bounded forcing tables. Preservation of this rank identifies the computations literally. F:basis can be applied anew to every large name of the prepared model. This last step is essential because there is no fixed bound on the names of targets of the surjections.

For the reverse use, M:H and F:hod yield $\Psi_\sigma$ in $D=\operatorname{HOD}^U$. The certificate includes the cumulative hierarchy, with one universal check excluding omitted subsets. For the resulting $t\in D$ and bounded $\varphi$, transfer of $\forall u\,\varphi(t,u)$ requires only a transitive submodel of $D$ containing $t$. Htransfer keeps the entire ordinal field of the pointed code even when its edge set is empty. Hmodel supplies the height and class assertion. Since $q\in D$, parameter substitution puts the receiving model inside $D$, so the bounded matrix descends. These are different arguments for preservation of the same assertion. The introduction identifies F:hod and F:bounded separately.

## XH05. F:forward and the assembly

For $A_2\Rightarrow A_1$ in consistency strength, F:realize applies over the supplied choice ground and G-small gives the class assertion in the resulting set extension. For $A_2\Rightarrow A_3$ the two class iterations come first with XH04's protection. The new ground $D$ has the required class, unbounded measurables, eventual GCH and $V=\operatorname{HOD}$. Thus it has a fixed definition parameter. The given condition works over $D$. F:common produces a model $M=D(A)$ with dependent choice and a set of streams, the specified rank and a choice set extension of $D$ containing $M$. F:exact gives $H^U=M$, with $U$ set generic over both $D$ and $M$. This gives the ground conclusion and global GCH. G-small applies to $D\subseteq U$.

In reverse, the common extension in symmetric groundhood has Choice, giving small violations of choice in $H^U$. A:ground supplies a choice ground $D$ of $U$ contained in $H^U$. C:rows and A:intermediate yield a symmetric presentation and hence a condition for the single conjunction by truth. G-small descends along $D\subseteq U$. This yields $A_2$. Only the Woodin and strong cases use Hreversal for $A_1\Rightarrow A_2$. Throughout, the class assertion in $A_2$ is on the choice ground.

## XH06. F:inner, F:general and J:projection

For the symmetric to ordinary transfer, (C3) protects the same condition by XH04. The ordinary to parameterized transfer uses F:realize over a choice ground with eventual GCH, then upward (C2) and F:parameter. With (C3$^-$) one can omit the arithmetic conclusion and use the ordinary ground directly.

The delicate move in F:inner is from $U$ to $\operatorname{HOD}^{H^U}$. Put $H=H^U$. By F:base and A:intermediate we have
$$
 U=D[g],\qquad D=\operatorname{HOD}^U,\qquad W=H[J]=D[L].
$$
Weak homogeneity and ordinal definability of the collapse over $H$ give $\operatorname{HOD}^W\subseteq\operatorname{HOD}^H$ by induction on rank. F:parameter passes down to $D$ and up to $W$, so F:base makes $W$ set generic over $\operatorname{HOD}^W$. The intermediate $\operatorname{HOD}^H$ has Choice. It is available in $W$ since A:intermediate takes a further set extension of $U$, which is then definable there with a ground parameter. The choice intermediate theorem therefore gives groundhood of $\operatorname{HOD}^H$ in $W$. The uses of (C2) go down from $U$ to $D$, up to $W$, and down to $\operatorname{HOD}^H$. Returning from the internal theory uses F:hod with the ordinary HOD assertion already given. The weaker F:short conclusions use exactly the preservation directions stated. F:general asserts only the implication toward the plain rank theory beyond its four equivalent theories.

In J:projection one similarly descends to the initial ordinary HOD. The preliminary set forcings keep $C$ by (C2), so (C1) continues to supply unbounded measurables. The rank protected by (C3) includes the code block, its locating cardinals, and all lower data. F:exact produces a set extension of the prepared choice ground, so (C2) puts $C$ in the final ambient universe. The assertion inside $H$ uses unbounded measurables, established by restriction of the high lifted measures.

## XH07. Finding

I found no unfulfilled preservation hypothesis or unsupported strengthening in these implications. This conclusion concerns their mathematical interfaces and depends on the stated component results. It is a same-team review.

Review completed on 24 December 2026 at 03:48:34 UTC.
