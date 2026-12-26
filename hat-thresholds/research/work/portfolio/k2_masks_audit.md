# Common masks and their use in the two-position forcing argument

I reviewed lines 6276–6800 of **work/run_coding_K2.tex**, their use at 6800–7113 and 7411–7830, and the relevant interfaces to the earlier finite rule, the light and heavy estimates, the many-column lemma and the diagram lemma. The source reviewed has SHA-256 `644E6132C030AABC6A2B209CED9B10CF7D7B3CC888328106AA0C29A9F05AB609`.

**Verdict.** The face approximation, common-mask selection, and transfer of the error to the adaptive minimum work. The forcing construction supplies the required per-mask laws, including the two exceptional singletons. I found no need to strengthen the matching estimate, require a bound on the eventual number of positions, or assume independence after conditioning on a successful selection. I give precise conventions below for several phrases susceptible to stronger, false readings.

**Scope.** I checked how the claimed earlier results are used, including their quantifiers. I take as inputs the finite rule's numerical credit estimates and theorems on matching, selector costs, heavy resources and coherent diagrams. This review does not independently prove those inputs or the appendix starting at 7831.

## 1. Order of choices

I use \(p_{\rm gate}\) for the gate probability, \(p_{\rm mask}\) for the probability of a nonempty mask entry, \(L_{\rm menu}\) for the menu bound and \(L\) for the length of a compressed row. In particular the very small \(p_{\rm mask}\) in (P5) never enters a pool-size requirement.

1. Fix the rule parameters, then a sufficiently large \(d=4q+2\), as in 4016–4053 and 7090–7109. The available alphabets \(B_M\), product \(B\), nonempty allowed set \(\Omega\), key bounds and optional mark bound are then fixed. If factors share a face, keep a factor identifier or group their values in a product alphabet. In the grouped convention a key identifies the component it reads.
2. Fix \(L\ge4\) and \(\delta=\varepsilon_0>0\) with \(2d|\Omega|(2\delta+6/L)<1/8\). This is possible because the ideal bound applies uniformly to every finite row length. No factor value is restricted in advance to the realized one-bit guesses.
3. Bound the number \(A\) of single-request templates and take \(Q=A^{2^{L(d-1)}}\). For instance, a local lookup has at most \(2^{|B_M|}\) truth tables even if the numerical line affects it. Put \(D_*=2d|B|2^{Ld}\). Choose \(0<p_{\rm mask}<1/(32D_*)\), then \(w,w_i\) as in 6603–6605, then \(0<\varepsilon<w/(16|B|)\) and the face discrepancy tolerance. Finally choose \(n>32D_*/\min_i w_i\) large enough to obtain (P3) and (P5) together.
4. Fix the mask arrays once. The diagrams, slot sets, physical positions, batch sizes, laws and all visible announcements may now depend on these arrays, with arbitrary finite sizes. Their construction ends before the random substitutions in 6553–6565. In particular, one need not union-bound over possible diagrams or strategies.
5. Given these particular rows and announcements, draw the substitution and slot tables. For each realization choose representatives as in §3 below. Only then draw the independent compressed rows. The optimizing state may be chosen after all these draws.

The alphabet at step 3 keeps types, flags, equality patterns, predictions, marks, repaired signed coordinate indices and local lookup data. The bounded marks must be functions of the visible view, like the rest of the announcement. No numerical slot, mask, position, raw source name or exceptional mask value is carried in a color. A singleton flag can specify the type of a test or presence of exceptions. Whether the hidden mask *hits* an exception is checked separately. At every selected input the hit flags are false.

## 2. The face approximation at 6390–6501

Here are the explicit error and dependency checks. They matter because a bound chosen using the number of *refined* atoms at the same rank could be circular.

At rank \(t\ge2\) let \(A_t\) bound the product of the current alphabet sizes at rank \(t\) and the initial alphabet sizes below it. These bounds are available on entry to this rank. Choose
\[
  0<\lambda_t\le \frac{\varepsilon}{d\binom dt A_t}.
\]
A witness product for (P4) is measurable after adding the corresponding bits to the immediate subfaces. The conditional expectation of the atom indicator changes in \(L^2\)-norm by at least \(\lambda_t\), by its correlation with this product. All other squared projection norms are nondecreasing. Their sum is at most \(\binom dt\) by the probability-vector inequality. Thus at most \(\lceil\binom dt/\lambda_t^2\rceil\) refinements suffice. This gives uniform bounds for the next rank.

For a fixed atom at this step, telescope the rank-\(t\) indicators against their conditional probabilities given the immediate subface colors \(D_S\). At the term for \(S\), hold \(x_{I\setminus S}\) fixed. Each other factor depends on a proper subset of \(S\), including an already substituted kernel on a different face of equal size. Assign each such factor to one immediate subface containing its variables and multiply within each group. Integrating indicator level sets extends (P4) to these \([0,1]\)-valued products. This gives total variation cost at most \(A_t\binom dt\lambda_t/2\).

The next replacement redraws each \(G_S\) independently from \(\pi_S\), then draws the rest of its current color given \(D_S,G_S\). Complete null classes arbitrarily, retaining the prescribed \(G_S\) component. For each \(S\) the cost averaged over the actual lower faces is bounded by
\[
 \tfrac12\sum_{a,v}\big|\Pr(G_S=a,D_S=v)-\pi_S(a)\Pr(D_S=v)\big|
 \le \tfrac12 q_S l_S\kappa.
\]
Here \(q_S,l_S\) bound the alphabets of \(G_S,D_S\). Each event \(D_S=v\) is a product of immediate-subface tests. The refinement bounds now allow \(\kappa\) to be chosen small enough that the cost summed at each rank is at most \(\varepsilon/(2d)\), with \(l_S=1\) at singletons.

The lower input needed by these new kernels is the refined vector at rank \(t-1\) and initial colors below that. At the next rank the comparison concerns exactly that vector. Total variation contracts under the previously constructed kernels. In particular the proof never has to retain a joint approximation of the original rank-\(t\) variables **and** every new rank-\((t-1)\) refinement. Singletons start independently. Generating upwards with fresh auxiliary randomness gives the stated deletion functions of a shared seed and the states on subfaces of the deletion face. The seed is independent of the generated face states.

For the random masks, the number of product tests on \(S\) is at most \(2^{|S|n^{|S|-1}}\), absorbed by the exponential tail for \(n^{|S|}\) independent entries. For a fixed completion problem, the entries defining membership of \(z\) in \(D\) are distinct from the extra entry on a foreign line, even with the same factor. Different \(z\)'s use disjoint sets of entries. This gives the two binomial counts in (P5). With \(d,B\) fixed, the number of such requirements is polynomial in \(n\). The simultaneous form permits choosing a foreign line after inspecting all the arrays.

## 3. Representatives and the exact conditioning argument

Write \(T\) for all hashes, offsets and slot maps. Given \(T=t\), record the response on **all** \(y_{-i}\) at each \(x_{-i}\). The family structure is constant across masks. Consequently the hashes and offsets of any requested source can be recorded without using \(x_i\) or \(y_i\). The local-line predicate uses the entire displayed line. The local sign value is evaluated later.

For fixed \(t\) and \(b\), the face lemma gives actual mass \(w_b\) within \(\varepsilon\) of \(w\). If \(P_b\) and \(Q_b\) denote the actual and synthetic conditional color laws, then for any event \(F\)
\[
 w|P_b(F)-Q_b(F)|
 \le |w-w_b|P_b(F)+|w_bP_b(F)-wQ_b(F)|\le 2\varepsilon.
\]
Draw one synthetic seed for all \(b\), and use the conditional kernels of the maximal couplings at the resulting synthetic vectors. Sampling a tuple from \(\nu_b\) conditional on its actual color vector gives unconditional marginal \(\nu_b\) at each \(b\), still with \(t\) fixed. The chance of any color mismatch is at most \(2|B|\varepsilon/w<1/8\). No independence of the representatives is used.

Before rejection, conditional on an occurring \(x_{-i}\) under \(\nu_b\), \(x_i\) is uniform on \(D\). At fixed \(t,y,x_{-i}\) the two requested positions, their line descriptions and their sets of exceptional singletons are fixed. Thus a foreign hit costs at most \(2np_{\rm mask}w_i/(nw_i/2)=4p_{\rm mask}\) per position, and either singleton at most \(4/(nw_i)\). This bound uses the actual announcement at that view, so no count of possible positions appears. Summing over two positions, \(d\) labels, \(|B|\) states and every cube point costs less than \(1/4\) by §1.

Let \(E_t\) be simultaneous agreement and no hits. Its conditional probability exceeds \(1/2\) for every \(t\). Keep the original law of \(T\) and use the conditional law given \(E_t\) **separately at each \(t\)**. For any nonnegative function \(g\) of \(T\) and one representative this gives
\[
  \mathbb E_{\rm selected}\,g(T,x^b)
       \le 2\sum_x\nu_b(x)\,\mathbb E_T g(T,x).
  \tag{1}
\]
There is no claim that the selected hidden mask stays uniform on its completion set, or that announcements remain independent of their local substitutions under the selected law.

Fix \(x,y,i\) in the expectation on the right of (1). The announcement and the list of at most four primitive sources are determined outside label \(i\), counting a fallback even at a foreign line that could hit. The local substitutions are independent of that information. At fixed \(y\), conditional on all hashes, the fresh offsets give a product of fair source signs. Sampling the slot from its conditional law thus restores (P1). A hash collision of distinct listed sources costs at most \(\binom42/L\). The union of a collision and any error at either nonexceptional position costs at most \(6/L+2\delta\).

Apply (1) to that union's indicator. On \(E_t\) it dominates the discrepancy of the two success indicators because every local line really completes at \(b_M\) and all other copies use their fallbacks. Summing over \(i\in I\) and \(b\in\Omega\), then averaging over \(y\), proves (P2). The union over the whole cube was used to prevent hits and response mismatches. **There is no union over the cube for (P1) errors or hash collisions.** This distinction allows \(L\) to be fixed independently of the later row sizes.

## 4. Interface to the finite state space and the ideal estimate

**Address separation, 6809–6923.** In a low operation use a single column for each distinct \((A,u,Y)\). At \(i\in A\), \(M=A\setminus\{i\}\) gives
\[
 T_M\setminus\{i\}=I\setminus A,\qquad A=M\cup\{i\}.
\]
The map to \((M,u,Y)\) is injective at each label using a line. Two local columns with equal \(M\) must use the very same \(u\). Thus distinct local columns in one family have distinct \((M,Y)\). At a displayed residual label \(i\notin A\), the requirement at \(u_i\) is a single-mask equality. On lower-game representatives the test is avoided by the singleton exclusion. Its other completions use a fallback. This is different from a one-bit factor on \(\{i\}\), whose only possible line is empty and local.

For clarity, take the key to be a canonical encoding of the seat, the recoverable public parameters, other residual labels and signs, predicted sign, and the common interval record when applicable. The record at 2838–2844 consists of tag data and placeholders. A true singleton sees it unchanged by 2871–2875. Inserting \(i\) and the predicted sign recovers a unique program on a win. Conversely the program and its winning label determine the one canonical key. Any optional extra index should be included in the program identity, or omitted if redundant. Allocate independent unused flags for all nonwinning or inconsistent keys. This prevents two syntactically different local keys from being aliases of the same winner at the same label. A separate numerical line does not require a separate basal flag.

**Two signs, 6708–6780 and 7789–7799.** Injectivity of the hash repair is local to one request. For each fixed visible input, preserve repetitions and separate every pair of distinct first and fallback sources. The resulting coordinates may change when the visible input changes. Requiring global injectivity across an unbounded family of sources into \([L]\) would be impossible.

Each sign at fixed \(b,y_{-i}\) is a first coordinate times a constant or a separate fallback coordinate. Their product has mean zero unless the first coordinate cancels and there is no fallback. In the latter case the conditional mean of the score is \((1+a_1a_2m_1m_2)/4\). Thus centering at \(1/4\) generally fails at fixed hidden flags. For example, a first sign and a copy with grant \(+1\) against two positive predictions have success probability \(1/2\).

Here is a precise version of the independence convention at 7795–7797.

> There is one independent fallback per distinct multiplier index, independent of the first sources. The same fallback or local flag may occur in two families. Their first coordinates in a single request are distinct. Within a family two selected copies have distinct multiplier indices, and two local copies have different flag addresses.

This matters when multiple matched coordinates belong to the same later interval. Likewise the two offsets of one private label bit use the **same** sign. The one-bit operations have only one later column each, so a pair reusing that bit has distinct first coordinates. The distinctness of private multiplier coordinates in the sufficient condition at 6749–6778 is needed within a common family. Distinct first coordinates already prevent cancellation across families.

I also checked these cases by exact finite enumeration with \(L=4\). Take the ordered multiplier pair from \(1,V_0,V_1,F_0,F_1,\xi\), where the \(V\)'s are fallback coordinates, the \(F\)'s are distinct local endpoint signs and \(\xi\) is a reusable one-bit sign. Use all 36 pairs for different first sources. For a common first source omit equal multipliers and pairs combining \(\xi\) with a second nontrivial multiplier, leaving 22 pairs. In each case enumerate every map of the distinct first and fallback sources into four coordinates. On any collision replace the map by the injective order of first appearance. Enumerate both predictions independently, absorbing offsets into them, then all local sign values and all 16 cube inputs. Of 2,272 case-and-map combinations, 1,376 required repair. All 14,592 fixed-state success counts agreed with the conditional formula above, and all 9,088 averages over local signs equaled \(1/4\), across 233,472 score evaluations. This checks the algebra under the stated endpoint realization. The probabilistic argument for the chosen maps is (1).

**Conditioning for the ideal estimate, 7030–7109.** Fix the reduced response functions first. They are defined on the whole product \(B\), including states that the actual upper rule will discard. The distribution used to prove the ideal minimum need not be the product distribution used to construct the mask arrays.

* For the provisional closed tests fix gates, \(z\), the pairing pattern, and independent tapes for shifts and menus. Keep the base rows \(y_i\), the one-bit coordinates \(\xi_i\) and all auxiliary endpoint coordinates random. The tables include every hypothetical one-bit key. Their construction never filters the table to the realized bit, so the new one-bit coordinates can be independent of the table-generation tapes and basal signs. An observed resource \(M\ni i\) uses only endpoint signs of labels outside \(M\) and its own selectors. A fixed resource using an alternating list has the same property by using a product of fresh signs at its distinct participating labels.
* At a closed \(i\), fix other enlarged rows and selector values. The response is now fixed. Every own local grant is unedited, with a fresh private endpoint sign times a fixed offset, or the one-bit sign in a one-bit operation. A different family leaves two distinct first coordinates in the product of the tested signs. Within a family distinct copies leave separate multiplier coordinates. The three nonconstant terms of the centered indicator consequently have degree at most four and coefficient absolute sum at most \(3/4\). This checks the row hypothesis at 4886–4900. Conditioning on the realized hidden flag table instead would invalidate it.
* For open tests the reference calculation integrates over the actor's own base row, including its one-bit coordinate. With gates fixed, observed tables involve no \(z\) and no closed-resource menu seeds. An open observer \(i\) is in every missing set it observes and in each of its children. Any candidate gate used there is its own or a predecessor's, and the additional movable-list gates are at common predecessors. Hence the target choice does not reveal gates in blocks to which \(i\) points. This assertion uses the original gate law with local fallback on undersized pools. One may charge \(d\) on the exponentially small simultaneous bad event afterwards.
* When freezing open probes for the heavy estimate one may expose the base rows, including all one-bit coordinates, and the fixed large-count alternating resources. The latter have no editable entries or dependence on \(z\). The remaining closed basal entries then consist of singles and complementary pairs. A repeated flag in one probe gives one requirement or makes the probe impossible. The auxiliary endpoint factors at closed resources are never separately disclosed to the probe. These exposures are for the open-probe estimate alone. They are not imposed when applying the closed-row centering argument.
* In the light estimate the closed-resource selectors vary over the entire provisional selector cube. The closed-resource menu tapes are independent of the open preprocessing, including on pairs of tuples differing by a resampling. An adaptive heavy change is made afterwards. A change of a closed table at \(M_*\) does not regenerate flags at its predecessors. Consequently the observer charge is confined to the changed resources, with the possible predecessor loss handled in the upper credit calculation. The supremum over provisional selectors in (H) is inside expectation. No independence of an optimizing selector from the rows is required.

These checks explain why a simultaneous estimate for full response functions suffices. For every realization of the ideal experiment the constructed admissible state is an available competitor in the pointwise minimum. Minimizing over the one-bit values as well can only improve this inequality. Closed centering is a claim about the provisional functions at fixed selector input, before choosing the optimizing input.

## 5. The forcing law and the two exceptions

At 7476–7501 and 7511–7753 the pertinent invariant is that each old face retains *all combinations* of its slots' retained descendants. A designated word at \(i\) is read on its singleton tag. A player's decided announcement is read on the deletion face. After any further copying these readings persist. This makes announcements genuine functions of the other slots and masks, even if the deterministic construction of the diagram inspected information at every label.

For a trial operation at 7613–7667, fix the old occurrences and all allowed center-slot choices. Keep the center slots fixed during the trial passes. Inside-star lifts require only outside splitting. Let \(K_{ij}\) be the finite set of newly frozen designated positions of outside label \(i\) in pass \(j\). The following explicit construction suffices.

> Process all descendants in the current record before sampling any history. Over every old slot of each outside mask use the full formal path space \(\prod_{j\le n}\{-1,1\}^{K_{ij}}\) through pass \(n\), with a dummy fair bit even at a physical exception. Allow \(K_{ij}\) to be empty. Do not prune trial paths before choosing the matching columns. At each pass one can choose the next trial column above all previously used columns and currently frozen positions.

Each \(K_{ij}\), the exceptions, and the current finite record are determined by this construction on the entire finite tree. They are independent of which path will later be sampled. Each occurrence has at most one outside label, so its reading on the corresponding old slot is a function of that label's path alone. Concatenating the readings over all old occurrences, center choices and masks of \(i\) gives a fixed finite palette despite the growing number of descendants. The deterministic center vector can be included as a separate row. This verifies the input at 5606–5612 and 5973–6011. The selected moving sets refer to seed positions. They need not be the selected column numbers on vertex stacks.

Apply the many-column conclusion to these vectors. It supplies common cuts and column indices, with one selected position pattern per label common across its masks. A plus imposes equality of the entire vector, so every needed stack agrees simultaneously. The single shared formal path in the *selection of the sets* permits different final path laws at different masks. Each face uses at most one mask per label. A deterministic center row is taken with all pluses. An operation without any later test may be skipped or given one empty later column.

At a fixed outside mask \(x\) let \(V\) be independent fallback signs and \(J_x(V)\) the pattern prescribed at 7669–7675. Conditional on \(V=v\), take the matching coupling of the path \(t\) and reduced ideal signs \(U\) for \(J_x(v)\). Its \(U\)-marginal is the same product law for every \(v\), so \(U\) is independent of \(V\). If \(\lambda_x\) denotes the old law, the new joint law is exactly
\[
    \lambda_x(ds,dR_{\rm old})\,
    \Pr_V(dv)\,\widetilde\mu_{J_x(v)}(dt,dU).
\]
Here \(\widetilde\mu_J\) denotes the matching coupling at pattern \(J\). The last two factors are common to every old slot \(s\). Retain every positive-mass path over each such slot. This preserves every old mismatch probability without accumulating error through later batches. The selected path can be heavily dependent on \(V\).

For a new physical position, its pass may have prescribed a bit arbitrarily at one mask. For a copy there may also be one mask singled out for equality by its later test. Outside this union the physical sign equals the pass sign and the correct multiplier is the line lookup when completed, otherwise the corresponding fallback. The coordinate estimate (N0) therefore gives (P1) after averaging over \(V\). A copy does not inherit an exception of its first *physical* position, because (N0) compares it directly to its signed *latent* first coordinate. No propagation along a chain of physical copies is used.

The padding at 7525–7530, 7578–7583 and 7699–7715 is important. At the selected mask complete partial words on all slots before bringing the stronger star back to the full diagram. Extend the other masks with fair seeds, retaining dummy coordinates at the exception. Installing these fresh Cohen bits first ensures that the incoming star agrees with the new restriction on all designated words. The earlier-cut second lifting clause now applies without rematching the batch. A proper face may be extended to an admissible full tuple to certify its score, since all choices used in the view have already been made on its tag.

## 6. Final adaptive inequality

Let \(D\) now denote all selected reduction data. For each fixed \(D\), the entire response system is legal for the ideal estimate. The estimate for the actual error is averaged over \(D\). These two quantifiers are compatible by the pointwise inequality
\[
 \min_{b\in\Omega}\sum_i Z_i(b,y)
 \le \min_{b\in\Omega}\sum_i\widehat Z_i(b,y)
      +\max_{b\in\Omega}\sum_i|Z_i(b,y)-\widehat Z_i(b,y)|.
\]
The same bound holds for absolute changes of minima with a common additive loss. It allows the optimizer to see every row and all selected data. A guarantee only for a randomly chosen state independent of the data would not justify this step.

Taking expectations and using the two separate budgets yields at most \(d/4+1/4=q+3/4\). Some full cell with an admissible state has integer score at most \(q\). The deletion-face decisions and the frozen words belong to a single full-face condition below \(p_*\), as required at 7775–7811. The \(m+2\) subsequent steps to the upper endpoint have at most four flat steps, so one of at most five strings of increments has length at least \(\lceil(m-2)/5\rceil\). This verifies the final arithmetic of the transfer.
