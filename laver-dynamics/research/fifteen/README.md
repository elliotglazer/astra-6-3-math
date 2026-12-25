# Column fifteen and the diagonal in finite Laver tables

Start with Laver_fifteen.pdf. All three manuscripts compile with
pdfLaTeX and have their bibliographies in the TeX source.

## Reading the proofs

* For column fifteen, read Sections 2–4. The direct proof uses two
  square estimates, the shifted bound in Laver_atoms, and the prefix
  calculations in Laver_twins. The endpoint at valuation 256 is handled
  separately.
* For the congruence below 2^64, use Sections 5–6 for the exclusions,
  the change-of-base calculation in Section 9, and Section 10 at cap B.
  The longer diagonal calculation in Sections 7–8 is independent of this
  route.
* For the entire diagonal and the exact first level where generator 12
  gives sixteen elements, read Sections 7–8. The final product calculation
  distinguishes the two lifts of row 2^256−3. Generator 12 uses row 11.
* Section 9 counts the growth levels. The universal twin and single-row
  conjectures are left open.

## Reproducing the finite checks

Run the following with Python 3.10 or newer and assertions enabled.

    python3 Laver_fifteen_checks.py

The program uses only the standard library. It includes the earlier
finite computations and requires no other files. The final run is
recorded in verification.txt. The additional checks include the two
square arguments' input triples, the transition tables, the indexed
actions at the last step, exhaustive tests of the composition lemma
through level 8, and both directions of the one-point test at three
small pairs of parameters. The checks of the counts use the proved
digit formulas. The program does not construct the enormous tables
or formally verify the proofs.

The companion manuscripts and their scripts are included for reference.
Their statements about the range reached refer to the bounds available
in those manuscripts.
