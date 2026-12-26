# Primary score estimate with local exceptions

This is the ideal independent-score specialization of the three-agent team's partition and Cauchy--Schwarz argument. It includes the scalar multipliers needed for the transfer step.

Let independent primitive data be grouped into masks \(V\) of at most \(k\ge2\) viewers each. At mask \(V\) there is an independent Bernoulli \(\beta\) bit for each possible applicant \(i\notin V\), among the independent primitive coordinates of the mask. Only the ordinary viewers in \(V\) observe it. Write \(Z_{V,i}=B_{V,i}/\beta-1\).

Take disjoint sets \(M,N\subseteq[d]\), put \(S=M\cup N\), and suppose \(|M|\ge\lambda d\) for a fixed \(\lambda>0\). Consider
\[
 \mathbb E\prod_{i\in M}\left(\sum_{V\not\ni i}h_{i,V}(x_i)Z_{V,i}\right)
           \prod_{j\in N}g_j(x_j).
\]
Here \(x_i\) comprises the primitive inputs visible to \(i\), and all kernels and multipliers are local. At all but \(\gamma d\) actors of \(M\), the kernels are nonnegative, sum to at most one, and satisfy
\[
 \mathbb E(h_{i,V}\mid x_i\cap x_j)\le a
                \qquad (j\in V\cap S).
 \tag{1}
\]
The other kernels may be signed, with all fixed moments of their total absolute mass uniformly bounded; the same holds for the \(g_j\), with \(|N|\le\gamma d\).

For any fixed \(C>0\) the expression above has absolute value at most \(\exp(-Cd)\), for large \(d\), by choosing \(a>0\) sufficiently small depending only on \(k,\beta,\lambda,C\), and \(\gamma>0\) sufficiently small after the moment bounds are given.

## Proof

Sample a label at each source \(i\in M\) using an additional private independent coin, with null outcome for missing mass. At an exceptional source normalize the absolute masses, keeping the signed total as a local multiplier; use a zero multiplier if all masses vanish. Cap the absolute value of an ordinary score by \(\beta^{-1}\). Every fixed moment of the product of absolute exceptional multipliers and \(g_j\)'s is at most \(\exp(O(\gamma d))\), by read-\(k\) Hölder. The implicit constant may depend on the indicated moment bounds. This remains true for each fixed number of duplicated copies below, grouping all copies of any primitive together. Choose \(\gamma\) small enough that the moment costs used are at most \(\exp(d)\), and also \(\gamma<\lambda/10\). We may keep only non-null labels meeting \(S\). Otherwise the resulting contribution vanishes after conditioning on every mask meeting \(S\), by the independent centered bit of the null-support target. These are local restrictions.

Choose \(k\) observer colors of small probability \(u=1/R_0\) each, with the remaining probability passive. Use independent random colors on the vertices of \(S\). For each observer group \(H\) take also an independent random set \(T_H\) of primary bit indices, including each with probability \(u\). A good source \(i\), with label \(v\) and \(v\cap S\ne\varnothing\), is eligible if \(i\) is passive and the members of \(v\cap S\) have distinct observer colors. Its probability of eligibility is at least \(p_0=(1-ku)u^k\). For each observer color \(H\) let \(D_{i,H}\) be the inputs of \(i\) visible to \(H\), augmented with the bits among these inputs whose indices belong to \(T_H\). Here the augmentation ranges over all of \(i\)'s ordinary inputs, including those invisible to \(H\). Test
\[
                  \Pr(Y_i=v\mid D_{i,H})\le\eta
 \tag{2}
\]
at the actual label, using a prescribed fixed label to compute the conditional probability first. Assume \(\eta\) small and \(a\) still smaller.

Except for a set of arbitrarily small probability of local inputs at each good actor, at least half of the eligible placements and random sets pass all tests. Here and below colors and index sets are sampled independently of the inputs until the conditioning step. To verify the assertion fix \(i,v\) and one prescribed eligible placement of the endpoints. For color \(H\), if \(j\in H\cap v\) fix the inputs common to \(i,j\), and otherwise fix nothing. The resulting conditional probability \(p\) of label \(v\) is at most \(a\), also in the second case by integrating (1). Make \(R_0\) trials by randomly partitioning the other vertices into \(R_0\) equiprobable classes and partitioning the bit indices independently into \(R_0\) classes, using one of each per trial, with the prescribed endpoint included in every trial where applicable. The remaining independent coordinates are read by at most \(k\) of these trial observations, at most \(k-1\) from their viewers and once from their own bit index. Thus the chance that \(k+1\) specified trials fail simultaneously is at most \((p/\eta)^{1+1/k}\). There are at most \(k\) failures plus the number of failing \((k+1)\)-tuples. After multiplying the constant term \(k\) by the indicator of the actual label and summing over labels, the resulting mean failure fraction is at most
\[
                 k/R_0+O_{R_0,k}\big(a^{1/k}\eta^{-1-1/k}\big).
\]
The same reasoning bounds the conditional expected excess above \(k\) failures by the expected tuple count. Apply Markov to that excess, summing over labels and the bounded number of possible prescribed placements. Take \(R_0\) large depending on \(k\), and \(a\) sufficiently small for the desired exceptional probability.

Repeat the placements for \(R\) independent rounds. For each locally typical good actor the probability of fewer than \(p_0R/4\) eligible successful rounds is \(\exp(-\Omega_{p_0}(R))\). For labels null or not meeting \(S\) declare the local test successful for the purpose of this failure estimate only. By averaging choose a deterministic schedule of vertex colors with arbitrarily small average local failure probability over inputs and the still independent index sets. This uses large fixed \(R\) and then small \(a\). Each such failure is local, with every bit-index membership read by at most \(k\) actors, so the read-\(k\) bound shows that a fixed positive fraction of failures has probability at most \(\exp(-C'd)\) for any prescribed constant \(C'\). Indeed discard the small exceptional set of actors with individually large failure probability and sum the intersection bound over at most \(2^d\) subsets.

Now, for an input and label profile, force \(T_H\) to include all the indices \((Y_j,j)\) of sources \(j\in M\cap H\) in the round. This has precisely the law of the random sets conditioned on these inclusions. The number of newly revealed bits at actor \(i\) is at most the number of incoming arrows \(j\to i\) with \(i\in Y_j\). At most \(kd/K_0\) actors have more than \(K_0\) such arrows. At all other actors the conditional probability in (2) increases by at most the factor \(\min(\beta,1-\beta)^{-K_0}\), since the extra bits are independent primitives. No adaptivity issue arises: for every fixed choice of added indices this is a pointwise conditional probability bound. Choose \(K_0\) sufficiently large in terms of \(k,\lambda,p_0\). With the enlarged threshold \(\eta'=\eta\min(\beta,1-\beta)^{-K_0}\), the forced rounds therefore have a round with at least \(c d\) qualifying actors, for some \(c>0\) depending only on \(k,\lambda,u\), outside probability \(\exp(-C'd)\). The probability estimate uses the coupling by adding bits to the original independent sets. The test for the first successful round only uses the forced sets and the enlarged threshold. We may discard the failure event by Cauchy--Schwarz and the moment costs, choosing \(C'\) sufficiently large.

Return to independent index sets by inserting for every round and color the density
\[
 u^{-|H\cap M|}\prod_{j\in H\cap M}\mathbf1_{\{(Y_j,j)\in T_H\}} .
\]
In a contributing profile every label is non-null, and the indices are distinct even for identical targets. The density costs at most \(\exp(O_u(Rd))\). Freeze the index sets. Select the first successful round and its exact qualifying set \(A\). The indicators expand as a sum of \(\exp(O(Rd))\) products of local indicators by specifying the success patterns and expanding complements. Keep the affirmative tests for actors in \(A\). Thus all targets from \(A\) avoid the passive part \(P\), and all hidden bits in any observer group \(H\) have indices in \(T_H\).

For each group \(H\) in turn, duplicate the primitive coordinates touching \(A\) that are invisible to \(H\) and whose bit indices do not belong to \(T_H\), treating private coins in the natural way and earlier copies as a vector. The \(H\) factor is independent of these coordinates: for the hidden score this follows by writing its local expression as a sum over permitted indices. Conditional Cauchy--Schwarz removes that group, costing at most \(\exp(O_{k,\beta}(d))\) including the already bounded exceptional moment costs. After \(k\) steps the passive factors occur in \(2^k\) copies.

Fix everything except masks avoiding \(P\). Every passive request and local multiplier is now fixed. A source \(i\in A\) whose first target never recurs in another copy of that source gives a unique independent centered bit; the other sources use their own separate indices even when they name the same mask. Thus a nonzero contribution requires every \(i\in A\) to repeat its first target. For any other copy the shared source inputs lie in \(D_{i,H}\) for a step \(H\) at which the copies differ. Conditional on these shared coordinates, the chance of a specified qualifying first target is at most \(\eta'\), by averaging the corresponding bound given \(D_{i,H}\). The copies' remaining source inputs are independent. Summation against the second-copy probabilities gives a matching probability at most \(\eta'\). By the union bound and read-\(k\) Hölder the chance that all the sources match is at most \((2^k\eta')^{|A|/k}\). A further Cauchy--Schwarz absorbs the exceptional multipliers. Take the \(k\) square roots and pay the expansion cost. Choosing \(\eta\) small after \(R\), then \(a\) sufficiently small, gives the desired bound. All estimates use only finitely many moment orders fixed by \(k\).
