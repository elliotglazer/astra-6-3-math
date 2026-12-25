# Reproduction

From this project's directory:

```sh
sha256sum -c SHA256SUMS
bash formal/check.sh
python3 verification/check_samples.py | diff verification/samples_output.txt -
```

The Lean check needs elan and Lean 4.36.0. The ordinal model, the ultraproduct theorems, the Euclidean condition, the existence of lists and the comparison of arithmetic in both directions also need Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Set `MATHLIB_PATH` to the `LEAN_PATH` of a built copy, including its dependencies. Otherwise the script reports those files as skipped. The Python script uses the standard library and comes from the original collection. It tests finite calculations from the full volume, including papers not reproduced here, and does not test the arithmetic theorems.

The six threshold papers were rebuilt from their TeX with pdfLaTeX without warnings. The extracted text agrees with the PDFs here. The four cited papers were not rebuilt.
