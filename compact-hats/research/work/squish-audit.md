# Squishing, permanent guides, and the lower witness in the height argument

This audit concerns the permanent-vector version without extra collapses. It uses the domain and object conventions of [Benhamou and Jirattikansakul, Definitions 3.3–3.13](https://arxiv.org/pdf/2302.07311#page=15). The order on data below is always in the direction of strengthening.

## Segment conventions

Write \(c\) for an upper cut, either the top or an active level, and \(a<c\) for the previous active level if there is one. The levels strictly between \(a\) and \(c\) are inactive. The ordinary rows in the segment include the active level \(a\) itself when present. Their common ambient row set is the endpoint \(\Theta_c\) of the upper cut. The entire vector \(U^c\) has entries at **all** \(h<c\), including entries made obsolete by earlier cuts, and is ordered by coordinatewise extension. At an inactive \(i\) below \(c\) the projected function \(V_i(\mu)\) likewise has entries at all \(h<i\) in the prospective projected system. Its values are never truncated. The constraints in that segment include
\[
 U^c_i\succeq [R_i],\qquad U^c\restriction i\succeq [V_i],
\]
where brackets mean evaluation at the appropriate inverse seed. These inequalities alone do not ensure addability. Impose also the hereditary addability condition below.

When activating \(i\) at \(\mu\), install the new permanent vector \(U^i=V_i(\mu)\). Retain **every** older permanent vector unchanged. Turn \(f_i\) into \(f_i\oplus\mu\), take the prescribed \(C_i(\nu)\) and \(R_i(\mu)\), and keep their row labels unchanged at that step. The rows of levels \(h\in[a,i)\) in this segment move by \(\mu\), with the left endpoint omitted if absent. In particular the already active boundary \(a\) moves its \(f_a,C_a,R_a\) rows. Its own permanent vector \(U^a\) does not move.

For inactive \(a<h<i\), write \(\eta^\mu=\eta\circ\mu^{-1}\). Replace \(A_h\) by its image under this injection. The transformed data obey
\[
 f'_h(\mu(x))=f_h(x),\quad
 C'_h(\xi)=\mu_*C_h(\xi),\quad
 R'_h(\eta^\mu)=\mu_*R_h(\eta),\quad
 V'_h(\eta^\mu)=V_h(\eta).
\]
Here \(\mu_*\) simply replaces ordinary row labels and retains all heights, values, and columns. The last displayed equality is literal. The lower endpoint coded by \(\eta(\kappa_h)\) and the smaller extenders and parameters defining the output of \(V_h\) are unchanged. The level \(i\) and all levels higher than \(i\) use their previous row labels during this activation. A level strictly below \(a\) is unaffected. Global nesting holds since rows below \(a\) belong to the smaller endpoint \(\Theta_a<\kappa_a\), which \(\mu\) fixes, while all rows of the new segment below \(i\) lie below \(\kappa_i\).

## Hereditary addability

At each inactive \(i\), require all \(\mu\in A_i\) to contain the ordinary domains below \(i\) on the moving segment, to fix the smaller ordinal parameters as in the usual object convention, and to give a valid projected lower segment, including its measure-one tests, seed inequalities and the same addability requirements recursively below \(i\). This is a recursion on cut height. At a previous active boundary the earlier segment is unchanged.

To arrange this, work upwards. At the seed at \(i\), the lower ordinary data are recovered by inverse reindexing of standard rows. This applies to all their domains, object sets and their small values by size \(<\kappa_i\). The projected guide outputs of earlier inactive levels and the already active vectors have codes below \(\kappa_i\). For the new vector at the cut take a representative with seed value the actual \(U^c\restriction i\), using the earlier-guide coding lemma. Thus the lower segment, including its guide comparisons, is recovered at the seed. Equivalently an existing \(V_i\) can be retained whenever its current seed already supplies a valid lower segment. After adding any necessary finite parameters to \(d_i\), shrink \(A_i\) to the required measure-one set. Continue upwards, preserving previous choices. In particular changes to earlier data, even just shrinking earlier measure-one sets, may require fresh thinning at later levels.

## Interchange and direct extension

For \(a<h<i<c\) inactive, \(\eta\in A_h\), \(\mu\in A_i\), there is an exact identity
\[
 (p+\eta)+\mu=(p+\mu)+\eta^\mu.
\]
In fact the data below \(h\) move by \(\eta\) on the left and by \(\eta^\mu\circ\mu\) on the right, giving the same row maps. At \(h\) one has
\(\mu_*(f_h\oplus\eta)=(\mu_* f_h)\oplus\eta^\mu\), and its active rectangles and addresses move once by \(\mu\) on either side. At the two new cuts the vectors on both sides are \(V_h(\eta)\) and \(V_i(\mu)\). Every intermediate inactive level has merely been reindexed by \(\mu\), with its output vector unchanged. The unchanged pieces agree. The same proof applies with no left boundary. Activations in different segments commute directly.

For validity of the identity at the level of conditions, proceed by induction on the height of the upper inactive level. Hereditary addability gives the validity of the projected lower segment after the upper activation, with all the lower transformed objects still there. For an earlier activation first, the preceding equality of the raw data identifies the projected lower segment at the upper object with an activation of that valid shorter segment. This verifies hereditary addability at each later level. Thus no previously available lower object needs to be discarded when forming a single activation.

If \(p'\) directly strengthens \(p\), and \(\mu'\in A_i^{p'}\) projects to \(\mu\in A_i^p\), then \(p'+\mu'\) directly strengthens \(p+\mu\). On old rows \(\mu'\) agrees with \(\mu\), and its injectivity prevents a new row from moving into an old image row. This gives the object projections and the pointwise extension for \(R,C,V\). The new permanent vector extends the old by the original pointwise order on \(V_i\). Consequently any finite sequence of direct steps and activations can be normalized to increasing-index activations followed by one direct step. These formulas give transitivity and support the usual predensity argument for fully compatible fat trees. Specifically, normalize an arbitrary extension. At a requested next branch index, take its old projected object if the extension has already activated that index. Otherwise insert an available object there, pulling it back through the higher activations by the image formulas. Full compatibility places that original object in the required successor set. Repeat finitely and interchange to put the chosen branch first.

## Retaining omitted coordinates in an upper factor

Once \(i\) is active, the upper factor retains *all* guide coordinates indexed below omitted levels in each of its vectors \(U^c,V_k\). Their inequalities against one another continue to be imposed. Ordinary data at omitted levels are not tested there. They live on the other side of the active cut. The lower factor includes \(U^i\) in its entirety. Thus the two factors have distinct vectors. The upper factor retains \(f_i,C_i\) and, where desired, \(R_i\). In the height argument \(R_i\) is handled by its separate antichain test. This factorization holds after an active cut. Gluing a strengthened projected upper tuple to a condition in which \(i\) is still inactive can require a fresh representative for each higher \(V_k\), and upward rethinning. New representatives extending the projected old ones exist at the seed because the updated upper vector already extends the old seed values.

## An essential timing point for the positive lower witness

In the weak-inequality version an arbitrary lower witness extending \(V_i(\mu)\) can have a seed vector incompatible with the current stronger \(U^c\restriction i\). Even equality before an upper sweep would be insufficient, because obsolete entries in the projected upper factor can be strengthened during the sweep.

Perform the sweep for **every** lower direct choice \(t\) independently and keep the entire positive/negative rectangle antichain for each choice. This uses exactly the same small number of choices at a fixed normal projection. Only **after the diagonal sweep**, with current permanent vector \(\widehat U^c\), restrict the family of lower choices as follows.

At the inverse seed of \(i\) require that the new permanent vector of the prospective lower choice at cut \(i\) extend \(\widehat U^c\restriction i\). This latter object belongs to the ultrapower by the earlier-guide coding lemma. Equivalently introduce a function \(W_i\) representing \(\widehat U^c\restriction i\) and require the prospective lower vector to extend \(W_i(\mu)\) pointwise. If more parameters are needed, enlarge the input domain and project the old sweep tables back. The rectangle row set for the old antichains stays unchanged. The projected old lower data are still valid with this stronger vector, since strengthening the upper vector alone preserves all its seed inequalities.

Form the positive-versus-incompatible dense rectangle dichotomy over just this restricted family of lower choices. This is a restriction of the family of antichain tables, not an assertion that the earlier single unrestricted dichotomy remains valid. In the ultrapower take a maximal antichain refining the restricted dichotomy and select a compatible member using the actual guide \(\widehat U^c_i\). On the positive side the integrated lower witness now has a seed vector extending the **actual** old \(\widehat U^c\restriction i\), so it can be installed on these coordinates. On the negative side install a representative for \(\widehat U^c\restriction i\) as \(V_i\), or any stronger updated representative extending \(W_i\) pointwise after projection. Subsequent witnesses are forced into the restricted family. In the simultaneous all-negative case, proceed upwards extending these representatives to reflect any further strengthening of earlier guide coordinates. The seed inequalities and the retained full antichain decisions justify every such strengthening.

## Upper test and full projection for an active cut

Fix a cone with \(i\) active. Denote its lower factor, with the entire vector \(U^i\), by \(L\). The upper tuple \(u\) includes the active \(f_i,C_i\) and excludes the active rectangle \(R_i\). Write \(d=d_i(u)\). Let \(v\succeq u\) be any upper extension. There is a canonical injective row map
\[
 \rho_{uv}:d\longrightarrow d_i(v).
\]
List the new active levels strictly above \(i\) and below the next old active cut, in decreasing order. Starting at a row \(x\in d\), apply the final active \(f_k^v\) at each listed level to the current address. At the moment of each activation the rows currently belonging to \(i\) are in the domain of the activating object, so the overwrite records exactly this image. In decreasing activation order, subsequent lower activations do not alter that \(f_k\). The direct-extension and interchange identities permit this order for any extension. The map is independent of the presentation, and
\(\rho_{uw}=\rho_{vw}\circ\rho_{uv}\) for \(w\succeq v\succeq u\), since concatenating presentations gives the composed maps. Under pure activations with no new direct rows one has \(d_i(v)=\rho_{uv}[d]\).

On the full cone based at \((t,r,u)\) the map
\[
 (t',r',v)\longmapsto
 \left(t',(\rho_{uv}^{-1})_*\big(r'\restriction \rho_{uv}[d]\big)\right)
\]
is a forcing projection to the cone below \((t,r)\) in \(L\times D_b(d)\). Retain the heights under row restriction, even for empty row sets. The composition identity gives monotonicity. A lower strengthening reinserts independently, including any activations below \(i\). A stronger pulled-back rectangle reinserts on \(\rho_{uv}[d]\) and extends to the present rows by complete-subrows. In new columns fill any additional old rows injectively with values avoiding the prescribed ones. No new \(f_i\)-rows are needed. This gives the lifting property.

Consequently a dense table of lower and rectangle pairs deciding \(g(i)\) at the fixed upper tuple defines a name in the small product whose value agrees throughout the full cone. Indeed every full extension can be strengthened to meet a projected deciding pair. The lifted full condition extends the original condition at that pair since all its row data extend the transported rectangle. This also proves the assertion after a later enlargement of the upper domain or a later activation between \(i\) and the old cut.

For a projected open upper test based at \((t,r,u)\), first ensure every row of \(r\) is present in \(d\). Ask for a lower witness and a rectangle extending the transported \(r\) that yield the required full open property. In the height argument fix \(t\) exactly. In the dense scale argument allow all \(t'\succeq t\). These tests are open by the row composition identity and reinsertion. The latter test is dense for a name decision, by first reinserting the given data and deciding in the full forcing.

Suppose the projected positive result is a tree after direct extension to \(u^*\). For a pure terminal extension \(v\), every witness rectangle is supported on the image of \(d_i(u^*)\), even if this domain strictly enlarged \(d\). Pull it back to that enlarged fixed domain. The pulled-back rectangles have at most \(\kappa_i\) possible values since their supports and array sizes are below \(\kappa_i\), and \(\kappa_i^{<\kappa_i}=\kappa_i\). There are at most \(\Theta_i\) possible lower witnesses and at most \(T_{i,e}\) possible decided values in the scale calculation. Each new activation has critical point greater than \(\kappa_i\), so the full tuple of colors can be homogenized. If preparing the fully compatible tree requires further direct enlargement, retain this common pulled-back rectangle on its old rows. For every new leaf the old projected leaf still sees the same rectangle by composition and the direct-extension identity. Thus in the height argument one obtains genuine pure full leaves, and in the scale argument the fully compatible leaves predensely force the common ordinal.

In the rectangle antichain sweep **retain the upper strengthening even for a negative height test**. Bringing a new test rectangle's rows into \(f_i\) can require choices, and the negative height decision itself may need a strengthened upper tuple. The negative statement only persists in that cone. The total direct length remains within the original bound. To use one pre-overwrite pair across all objects at the normal coordinate, include the domains of all those objects first. Restore the pre-overwrite entries on the currently used object's domain when saving an upper strengthening, keeping all new rows. The resulting pre-overwrite function extends the old one, and for any of the other objects its overwrite extends that object's preceding overwrite. The upper tail's requirements involving the auxiliary block concern its domain and smaller fixed parameters, so the saved tail strengthening still applies.
