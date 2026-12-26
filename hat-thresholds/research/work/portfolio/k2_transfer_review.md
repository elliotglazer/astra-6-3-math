# Audit of the two-guess lifting argument

I reviewed the 690-line draft of `work/K2-lifting.tex` ending with
the run extraction, together with the signed matching and common-mask
lemmas and the interface in `run_coding_join.tex` and
`run_coding_interface.tex`. Line references below use that draft.

**Verdict.** The lifting mechanism works under its stated finite-rule
hypothesis, with one completion step needed when returning a partially
specified center word to the whole diagram. The product law on old slots
survives all later uses of matching. The argument needs a precise copying
invariant, including for slots whose physical bits are exceptional. The
mask reduction applies with the two singleton exceptions and the
address convention below. I found no need for a stronger matching theorem
or a second independent row at any matching step.

The lifting file takes the finite upper rule and the ideal score estimate
(621–627) as hypotheses. It does not by itself establish either hypothesis.
In particular a separate high-discard rule must satisfy the public-center
and visibility conditions at the time of the guess.

## Repairs to include

### Completing partial words before the return at 579–590

A center word inside a star is unrestricted. A new position can have
been specified on some old slots at the chosen center mask and left
blank on others. Simply writing fair bits at all different masks leaves
the frozen convention incomplete. Filling those blanks only in the full
diagram could also make the incoming star record fail to extend its
restriction. The same issue occurs when a permitted box first prescribes
a position only at some of the slots of its one mask (410–414 and 460–465).

I suggest adding the following passage before the return to the full diagram.

> For each center label take the union of its newly specified positions
> over the slots at its chosen mask. Complete these positions arbitrarily
> at every remaining slot of that mask in the star itself. This strengthens
> only Cohen words. Copy the full record over the retained outside paths,
> and use fresh fair bits at all other masks of each center label. Pull
> back the strengthened star over all new copies of its slots. The frozen
> full record and the strengthened star now have exactly the same designated
> words on the star. All other data of the incoming star strengthen the
> old restriction. The second lifting clause applies at the earlier cut.

At the two single-mask steps, analogously fill any blanks at the chosen
mask, and complete all other masks by fair splitting. Agreement with a
prescribed condition is required only where it already specifies a bit.

### Copying and sampling at 362–388 and 506–600

Make the following convention explicit. At a fixed label and mask let
\(s\) have the old slot law \(\lambda_x\), jointly coupled to all old
ideal signs. During the trial passes of one operation never discard
paths. If \(K_{i,j}\) is the finite set of fresh designated positions
at label \(i\) in pass \(j\), the descendants of *every* old slot are
indexed by
\[
                   t_i\in\prod_{j\le n}\{-1,1\}^{K_{i,j}} .
\]
Allow empty sets, and insert the dummy fair coordinate even at an
exceptional mask. New positions, exceptional masks and the finite record
on every descendant are fixed by processing the whole diagram. The
construction has not sampled an old slot or a path. Keep the center
slots fixed during trial passes. Inside-star lifts need splitting only
at outside labels.

After matching, at a given outside mask let \(V\) consist of fresh
independent multiplier signs, and form a pattern \(J_x(V)\) from the
prescribed line signs, the required singleton grants and these signs
elsewhere. A dummy \(V_\ell\) may be retained where the sign is forced.
Sample a coupling of the path \(t_i\) with the independent reduced
source \(U\), using the law for \(J_x(V)\) conditional on \(V\).
The law of \(U\) is the same product law for every \(V\). Thus
\(U,V\) are independent. The coupling at this mask can be written
\[
       \lambda_x(ds,dR_{\rm old})\,\pi_x(dt_i,dU,dV).
\]
Here \(\pi_x\) is the same for every old slot at the mask. In particular
\(\lambda_x\) is unchanged and every earlier mismatch probability
is preserved exactly. Keep the same positive-mass path set over every
old slot at this mask. The conditional law of the auxiliary choices
given \(t_i\) can stay in the coupling. No distinct copy is needed
merely to record an auxiliary variable.

On all faces use every combination of retained descendants of their
old slots. The ancestor map commutes with restriction. Hence pulling
the old records back gives a coherent diagram, and restricting the
trial star to these descendants gives a coherent strengthening of its
old restriction. Give different labels independent private randomness in
each cell. The construction makes no demands on a coupling of different
masks of the same label at this point.

### Indexing all later columns at 323–355

For the joined nomination rule a usable later index is the deduplicated
triple \((A,u,Y)\). Here \(A\) is the apparent missing set, \(u\) is the
entire visible mask tuple on \(I\setminus A\), and \(Y\) consists of the
seat, finite public program parameters, visible residual labels and signs,
and the predicted sign. All data of the same purpose already fixed by
the operation may be suppressed. Do not include unbounded slot indices or
vertex names in the finite key. For a candidate hidden singleton \(i\in A\)
use
\[
                  (M,u,Y)=(A\setminus\{i\},u,Y).
\]
Use an empty descriptor at other outside labels. In particular the line
has exactly the coordinates \(T_M\setminus\{i\}=I\setminus A\).
For each fixed \(i\), the triple reconstructs the active index, because
\(A=M\cup\{i\}\). Thus the map on indices using a line at \(i\) is
injective, simultaneously at every \(i\). All slot or vertex appearances
with one key use one later column. The grant condition is imposed on their
whole finite vector. Inserting \(i\) and its predicted sign recovers the
program on an actual singleton win. This is why a shared winning label of
two different programs uses distinct addresses.

When a different finite rule is substituted, its address scheme must
satisfy the same simultaneous injectivity, including any auxiliary
purpose separating later columns in one operation. If two copies of one
family reused exactly one local flag, their product could be constant.
The hash collision repair cannot fix a repeated flag of that kind.
Distinct line descriptions with different \(u\) at the same factor are
safe because at most one is local. This depends on the exact full line
used by `run_transfer_new_common_masks.tex`.

## Checks on the diagram induction

* **Stage order and restricted readings (17–215).** The one-pivot and
  two-pivot merges use fresh nonpivot views. A visible list with a new
  vertex could not have had an old entry, and a list meeting both
  differences occurs in neither original table. In the restricted orders
  specify that a bit antichain of \(v=(\beta,\tau)\) is chosen in
  \(P_\beta\). The announcement antichains are chosen in the final
  order below \(p_*\). These choices make the induction on preceding
  cuts explicit. Countability and elementarity put every condition of
  each allowed antichain in the appropriate model. The good-tuple
  thinning gives the tag intersection laws and places \(p_*\) below
  the first designated stage.
* **Generic diagram lifts (217–295).** A profile requiring a check has
  a newly imported vertex and union of tags outside the prescription.
  A star violation is witnessed by one tag outside its allowed masks
  or by two tags contributing distinct outside labels. One additional
  seat witnesses newness. These properties are tested on tag faces
  and their restrictions, so the first witness set is recovered by
  every seat outside it. An old view cannot contain the new vertex.
  A prescribed view cannot have the outside union. Every view used
  by a nonwitness is therefore fresh. Individual bit decisions are
  obtained by strengthening on the earlier tag faces, with all earlier
  decisions retained.
* **Single-petal lifts (398–433).** The center plus a single outside
  mask is an induced subcomplex inside the star. In a mixed profile
  the slot beyond that prescription is the only outside slot, hence
  every new vertex of that profile lies over the center. If the stage
  tag forces all vertices to use an outside label, there is simply no
  mixed profile of this kind. The nonpivots see both witnesses and
  the unique outside mask, so different masks may use different column
  pairs. Recursive single-petal lifts affect only the preceding cut.
* **Full lifts (435–493).** For the controlled stages \(S_\alpha\)
  is nonempty. The three witnesses can be padded in a fixed order.
  A witness union containing only one label would be just the slot of
  the imported vertex and would already belong to the prescription.
  Thus two distinct distinguished labels exist and are public outside
  the three seats. Every old table entry and top vertex is transported
  to its copies while making earlier bit decisions. No previous check
  changes. Before the controlled stages the unrestricted diagram lemma
  suffices.

## Why one-row matching suffices

For each trial pass \(j\), the set of current top occurrences is the
pullback of a fixed finite list from before the operation. The entries of
the color vector at \(i\) are indexed by old slot and old occurrence,
including every possible center slot assignment with which it occurs.
The same formal path through \(j\) supplies a unique current descendant
of each external slot on the list. A vertex on such a tag uses at most
one outside slot. Thus every component is a function of the one current
path at \(i\), even though the deterministic construction of its record
may have used earlier lifts at other labels. The center vector is
deterministic. All vectors have fixed finite length. This would fail if a
required tag could include two outside labels or if trial paths were
pruned after each reading.

Concatenate all mask vectors at \(i\) on that common formal path.
Finite simultaneous selection gives one sequence of column and cut
indices and, for each label, one family of moving sets common to all its
masks. Their orders identify the same position names at every mask of that
label. Apply the theorem to the deterministic center vector with all
indices granted. Empty outside rows are harmless. An operation with no
later column can either be omitted or use a dummy later index. One may
start the trial enumeration above all previously selected column numbers
and all currently frozen positions. This avoids accidental reuse of the
physical table columns across operations.

The moving sets select **seed coordinates**, which index fresh designated
Cohen positions frozen during the passes. They need not be the positions
of the selected common columns on the vertex stacks. Equality of the colors
at a grant controls the latter. Signed identification and the coupling
control the former. On the positive support of the chosen law every
required common-column equality holds simultaneously for all the old
slots represented in the vector. Only finitely many passes through the
last selected index are kept.

For a matched family use its latent first coordinate \(U_r\). At a copy
the ideal sign is \(U_r\) times the prescribed line sign when that line
completes, or times the private fallback coordinate otherwise. A singleton
test additionally excludes its specified mask. At the other masks this
test uses the private coordinate. The only other exclusion belongs to the
actual physical position's freezing step. Even when the first position
was excluded at some mask, a different copy can still be compared to its
latent representative there. The coordinate error bound for the copy
comes directly from the matching coupling. No union over the number of
passes, old slots or batches is required.

## Ideal multi-address interface and score

1. With two singleton exceptions the completion contribution \(2/(nw_i)\)
   per announced position in (P5) becomes \(4/(nw_i)\), so the same
   factor-two domination follows by increasing \(n\). No other probability
   bound changes. The regularity argument permits arbitrary visible masks
   and slot functions and records the entire response on the compressed
   cube. It fixes templates before the cube inputs are drawn. Local
   evaluations continue to read the hidden state at the selected address.
2. For the one-coordinate operations at 340–348 use one additional
   independent private sign \(\xi_i\), with its factor \(T=\{i\}\)
   independent of the other resources. Other labels may see it in the
   reduced lower game. In the upper table a seat sees its value only
   when \(i\) is present on its visible tag. When \(i\) is absent, the
   seat must specify a desired value using visible information alone.
   Absorb a target sign into the prediction. Appearances of
   \(\xi_i\) and \(-\xi_i\) are uses of this same private coordinate.
   They should not be counted as two independent basal flags. Reuse
   across different first families is harmless, since their first
   coordinates differ. The single later index in each such operation
   prevents reuse inside one family. Keep this sign out of the states
   observed by its owner.
3. In the joined rule the local table at a visible face must supply only
   the states at the corresponding observed resources. For a hidden
   singleton \(i\), the recorded key identifies a flag at resource
   \(M=A\setminus\{i\}\), invisible to \(i\). Two different local
   keys at the same label must denote distinct flags even when they
   are nominally unused. Supply fresh basal signs for unused keys if
   needed. The same flag can be queried in two different first families.
   Distinct first coordinates then still make the product nonconstant.
   A surviving open test that uses the same flag twice imposes one
   requirement or is discarded if inconsistent. This is the convention used by
   the heavy-resource argument.

4. The closed-label centering requires the endpoint representation in
   the separate interface. With an unedited complementary pair
   \(\pm\xi_i\xi_j\), each endpoint has its own fresh private coordinate.
   At fixed other rows and selector values, the state of every factor
   observed by \(i\) uses only outside endpoints. Each closed test is
   a degree-at-most-four polynomial after centering, with coefficient
   absolute sum at most \(3/4\). This argument uses the fresh private
   endpoint signs. Centering after conditioning on every hidden grant
   value would be false for a common first and copy. Open tests instead
   require the reference and edit estimates. The criterion (621–627)
   must hold for the resulting whole family of templates, including
   possible queries in two distinct resources.
5. A proper face may be extended to any compatible full mask tuple solely
   to certify the score of its profile. All prescribed guesses and all
   data actually consulted are fixed on their view tags. The extension
   cannot be used to choose among different guessed bits.
6. In the last pass each decision is made on its actual visible face,
   lifted using a one-mask box, and inherited by every descendant.
   Freezing the leftover requested positions requires only new Cohen
   words. Consequently a realized full cell of score at most \(q\)
   carries one legitimate condition forcing that score. Quantitatively
   (P2) and the ideal budget give an expectation at most
   \(d/4+1/4=q+3/4\), sufficient by integrality. The upper endpoint
   \(w=q+m-2\) at \(d+m+2\) yields at most four flat steps, whence at
   least \(\lceil(m-2)/5\rceil\) consecutive unit increments. There is
   no off-by-one loss in the first attainment of the corresponding
   thresholds.
