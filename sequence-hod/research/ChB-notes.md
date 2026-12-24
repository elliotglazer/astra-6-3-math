# The tableau forcing · Supplementary derivations

The [manuscript](../manuscript/sequence-hod.pdf) develops the raw order in the section **The tableau forcing**. These calculations detail the interactions among the profile bounds, partial maps and images of families of records. The [claim ledger](ChB-ledger.md) gives the dependencies. All calculations take place in the transitive choice model used for the forcing. In particular an ultrapower and its hereditary segments in these calculations refer to that model.

## 1. Blocks and bounds

Use the conventions of ChB:T1–T2. A support is a finite set $d(s)\subseteq\zeta+1$ containing $\zeta$ for a fixed countable $\zeta$. If $t$ is a tip, its block ends at $t$ and begins at the successor of the preceding tip, or at $0$ for the first block. In particular for successive tips $\omega,\omega+3$ the second block starts at $\omega+1$. All the columns before the block are still available for explicit entries.

At a measurable limit $\lambda$ of measurables, write $\chi(\lambda)$ for the next measurable when one exists. A record has critical point $\lambda$ and rank below $\chi(\lambda)$ if that bound exists. In a block with a larger tip critical point $\lambda'$, the rank of this record is below $\lambda'$ because $\chi(\lambda)<\lambda'$. Conversely a record in $V_{\lambda'}$ has smaller critical point, since the critical point itself occurs in the record. This equivalence survives projection, addition of explicit values and changes of the assignment enumerations. The rank bound is imposed also on sampled points in auxiliary ultrapowers.

A record of height $h$ and ceiling $t$ carries a profile through the columns $\nu<h$ of its block. At each such $\nu$ the length $\theta_\nu$ is strong limit of cofinality $\lambda^+$, and the retained $\Lambda_\nu<\theta_\nu$ dominates $2^{2^\lambda}$ and the supremum of all earlier lengths. The profile includes the extender $F_\nu$ and its test on all pairs of a seed in $H_{\theta_\nu}$ and a subset of $V_\lambda$. The seed test is a set. To compute it one needs only the quotient of representatives with finite ordinal supports and functions into $V_\lambda$. Any representative of an element in the image of $V_\lambda$ can be altered on an irrelevant part of its domain to take values just in $V_\lambda$, by the ultrapower theorem. This also handles every predecessor in the collapse of that quotient.

For $i<k$ the full test table at $i$ has hereditary size at most $\theta_i$. Indeed the seeds have a common coding space of size $\theta_i$ by well-founded relations on smaller ordinals, while $|\mathcal P(V_\lambda)|=2^\lambda$. A domain for the largest assignment in column $i$ is a subset of $J_\lambda=[\lambda,\lambda^+)$ of size at most $\lambda$. There are at most $(\lambda^+)^\lambda<\theta_i$ such domains. For a fixed domain, count the possible assignments by first bounding their range below $\theta_i$. For each bound the number is below $\theta_i$, and the union has size at most $\theta_i$. The whole assignment space has hereditary size at most $\theta_i$. Taking the earlier data together over the countably many $i<k$ therefore costs at most $\Lambda_k$ in hereditary size, even when their lengths have a singular supremum.

Consequently, at the $k$th seed all the earlier tables, assignments, domain enumerations and explicit values can be supplied as a single parameter in $H_{\Lambda_k^+}$. All the ordinals encoding the indices and shape are below $\lambda$. The largest assignment in column $k$ has range bounded below $\theta_k$ and belongs to $H_{\theta_k}$. Its smaller rows are restrictions to the supplied domains. These two facts are used separately when comparing assignments and when testing a given sample family.

## 2. Why the domain maps are partial

For each common cell of a higher record $S$ and lower record $v$ let the domain enumerations be $e^S,e^v$. When $S\succ v$ the lower length is $\min(|D^S|,\lambda_v)$. The partial map $\pi_{S,v}$ sends $e^S(i)$ to $e^v(i)$ for the indices below that length. Three properties are used at different stages.

* For $S\succ v\succ u$ the indices used in the second transfer are an initial segment of those used in the first. Exactly the indices below $\min(|D^S|,\lambda_u)$ survive, giving $\pi_{S,u}$.
* Across rows $r>r'>\nu$, the row restriction test requires the partial graph for $(r,\nu)$ to equal the restriction of the graph for $(r',\nu)$ on the smaller input domain. Thus if a transferred argument is later passed through the shorter row, the definedness and value are governed by the original row.
* Under direct strengthening, let $T',T$ be the new and old principals. Suppose $v',v$ and $u',u$ are two new points and their respective old witnesses, with $v$ above $u$. Each witness matches the maps out of the principal on the old input domain, including the undefined cases. Pick $\xi\in D^v$ and $\alpha\in D^T$ mapping to $\xi$. Such a preimage exists since $\pi_{T,v}$ is onto $D^v$. Then

$$
 \pi_{v',u'}(\xi)
   = \pi_{T',u'}(\alpha)
   = \pi_{T,u}(\alpha)
   = \pi_{v,u}(\xi)
$$

as partial evaluations. This gives the comparison between the two sampled levels even when the witnesses were chosen independently.

The principal seed calculation explains why these tests can be imposed. Let $j$ have critical point $\lambda$ and $e$ enumerate $D$ in length at most $\lambda$. The indices below $\lambda$ in the domain of $j(e)$ are exactly those in the domain of $e$. Thus at the seed the map from the moved parent takes $j(\xi)$ to $\xi$, with domain $j[D]$. Outside this set the map is undefined even if the input belongs to $j(D)$. For $D\subseteq D'$,

$$
                  j[D']\cap j(D)=j[D].
$$

The equality depends only on the two domains. Old entries can be tested at every preceding stage of a direct construction even after choosing independent new enumerations. The identical argument applied to two rows of one parent verifies the row restriction requirement.

## 3. Two restrictions of a record

For a principal tableau $T$ of height $t$, the restriction $T\uparrow k$ keeps all assignments in columns through $k$, including the rows above $k$, and keeps the explicit rows only through $k$. This is the seed for the test on $A_k$. If $v$ is a sampled record of height $k$, the projection $v\downarrow k$ deletes the rows above $k$, including the entire open column. This yields the new principal record at the inserted tip. No sampled point has an independent choice of its lower sets.

For any $X$ large at a seed $z$ and a map $p$ defined on $X$, the family $p[X]$ is large at $j(p)(z)$. This follows immediately from $z\in j(X)$. Three instances in ChB are worth distinguishing.

1. Projecting the ceiling to $k$ takes $v\uparrow i$ to $(v\downarrow k)\uparrow i$ for $i<k$. The critical cutoff of the image is the image of the cutoff because projection preserves critical points.
2. Converting a higher point $S$ after insertion at $k$ uses the lower point $v$ itself. In the relevant ultrapower this parameter is fixed. At every $l>k$ through the height of $S$ the conversion on $S\uparrow l$ is $(S/v)\uparrow l$. A discarded assignment whose row is above $l$ contributes no explicit entry in either result. The lower cutoff $\lambda_v<\lambda_{\rm point}$ holds at this seed.
3. Normalizing references in a fixed block uses data of earlier selected tips. All these data are below each relevant critical point, so the induced map at each seed is the same normalization. Its image preserves the tests also for a sampled parent.

For each operation the argument works pointwise even when different inputs have the same image. One uses any one preimage of a proposed higher point and computes the whole new lower family relative to it.

It is useful to check separately the source of the universal quantifier over all smaller points. In thinning an $h$th family at critical point $\lambda$, let $k<h$ and let $j$ be the $h$th embedding. The points of $j(A_k)$ having critical point below $\lambda$ are exactly the original $A_k$. They have rank below $\lambda$ by the bound of §1 applied in the target. Conversely all original points are fixed and belong to the moved family by elementarity. Therefore at $T\uparrow h$ one checks the already verified tests for $T$ on $A_k$ itself, both the domain tests and the lower measure test. A single seed check accounts for all smaller points at a level.

## 4. Interchange at two positions

Take positions $0<1<2$, with $2$ the original tip, $v$ sampled at $1$, and $u$ sampled at $0$ with $\lambda_u<\lambda_v$. Let $\xi\in D^T_{20}$. Exposing $0$ first yields either zero or the literal

$$
                   a^u_{20}\bigl(\pi^{20}_{T,u}(\xi)\bigr).
$$

If $1$ is exposed first, a defined transfer writes the token $H_{1,0}(\xi')$ with $\xi'=\pi^{20}_{T,v}(\xi)$. The input $\xi'$ belongs to $D^v_{10}$ by nesting. When $0$ is then exposed, the explicit entry in row $1$ at $\xi'$ becomes either zero or

$$
                   a^u_{10}\bigl(\pi^{10}_{v,u}(\xi')\bigr).
$$

The row restriction test on the transfer from $v$ to $u$ and composition give the original argument $\pi^{20}_{T,u}(\xi)$ in the defined case. Since $a^u_{20}\subseteq a^u_{10}$, the literals coincide. A failure at either transfer yields the same zero in both orders. This example explains why expressions at selected tips must be normalized after insertion. The general case of ChB:T6 also permits the second operation to return a reference at its own lower tip. The same partial-map identity gives equality of the arguments before any further substitutions.

Every intermediate choice comes from a pair of original records by the image rule. For fixed eligible labels, the two orders take the lower families to exactly the same sets. Below both tips they are ceiling projections through the lower tip. Between them they are projections through the higher tip followed by conversion with the lower one. Above both, the preceding equality is applied to each surviving record, as well as to the principal. Critical inequalities are unchanged. This is enough to rearrange a list while keeping specified labels on all the positions.

## 5. Exact lifting in the product

The orders at a selected cut are normalized separately. In the right factor, references across the cut remain formal. A product pair projects by evaluating all currently available crossing substitutions. To lift an actual direct strengthening, copy its left side and reconstruct the right blocks successively. A previously recorded formal value may have a different spelling from its projection. Reinstate that value on its old domain, using the earlier right tips already reconstructed, and copy the new values on all newly explicit domains. All old substitution witnesses survive, since old tip cardinalities stay fixed and old explicit entries agree after the further substitutions. Re-evaluation consequently gives the specified actual entry.

For a sampled height $h$, consider the set of all restorations from admissible pairs $y,w$ of new and old records. Every new point has some old witness after normalization and every such witness has a formal preimage. Taking all restorations therefore preserves the full image. To see why the measure tests hold without further thinning, fix a restored $v$ with witnesses $y,w$. For $i<h$ work below their common critical point $\mu$ and restrict to pairs $y_0,w_0$ from the two old lower families there. Use the normalized bare extension tests and the local domain test

$$
                 \pi_{y,y_0}\restriction D^w=\pi_{w,w_0}.
$$

The restorations of these pairs form a subset of the required lower family. Indeed composing the equality with the principal-to-sample maps and their old-domain agreement gives the principal-to-lower agreement, with the same undefined cases. This argument is in the source model. For the smaller family so obtained the ultrapower at $i$ uses $y\uparrow i,w\uparrow i$ as witnesses of membership at $v\uparrow i$. All earlier tips consulted by the restoration are fixed there. This verifies the lower test using only the two local parents. There is no need to code the principal of the whole block into the small parameter of a lower seed.

Since the lifted image is exact, the next step along a finite path may prescribe any individual point of that image. A lift giving only some stronger image could lose that point by thinning. This explains the stronger conclusion used for the one-position argument in [the Prikry calculations](ChF-notes.md).
