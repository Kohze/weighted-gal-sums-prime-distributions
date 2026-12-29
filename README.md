# Which weighted Gál sums determine a prime distribution?

**Robin Gounder** (Vaionex Corporation) and **Samuel Schmidt** (Vaionex Corporation and Cornell University)  
Research preprint · 29 December 2026 · [v1.0.0](https://github.com/Kohze/weighted-gal-sums-prime-distributions/releases/tag/v1.0.0) · [Correspondence](mailto:robin@vaionex.com)

[Read the PDF](https://github.com/Kohze/weighted-gal-sums-prime-distributions/releases/download/v1.0.0/Weighted-Gal-Sums-and-Prime-Distributions.pdf) · [LaTeX](https://github.com/Kohze/weighted-gal-sums-prime-distributions/blob/v1.0.0/Weighted-Gal-Sums-and-Prime-Distributions.tex) · [BibTeX](https://github.com/Kohze/weighted-gal-sums-prime-distributions/blob/v1.0.0/Weighted-Gal-Sums-and-Prime-Distributions.bib) · [Download all files](https://github.com/Kohze/weighted-gal-sums-prime-distributions/releases/download/v1.0.0/Weighted-Gal-Sums-and-Prime-Distributions-source.zip)

Which exponents suffice to recover a limiting prime distribution from weighted Gál sums? Under a bounded second moment we give a necessary and sufficient sampling condition. At a single exponent we recover a rescaled prime count and give sharp bounds for the difference between the counts of two prime sets.

Start with Theorems 1–3. Section 2 gives the support estimate. Section 3 inverts the entropy kernel and constructs examples attaining the comparison bounds. Sections 4 and 5 address the sampling criterion and finite alphabets.

The kernels act on squarefree integers. The comparison at negative error exponents assumes positive lower relative densities. The endpoint interpolation and the asymptotic inversion rely on the written arguments.

Companion paper · [Prime moments and sharp multiplicative resonance](https://github.com/Kohze/prime-moments-multiplicative-resonance/releases/tag/v1.0.0)

## What Lean checks

The principal Lean files for this paper are TensorSupport, Recovery, MovingDisk and SharpComparison. They cover the binary entropy inequality, finite tensor and support bounds, selected steps of the inverse argument, product decay and the cancellation used for sharpness.

Both repositories contain the same eight [Lean modules](https://github.com/Kohze/weighted-gal-sums-prime-distributions/tree/v1.0.0/lean). The 56 [axiom reports](https://github.com/Kohze/weighted-gal-sums-prime-distributions/blob/v1.0.0/evidence/lean.txt) cover selected declarations, including lemmas. Each lists only `propext`, `Classical.choice` and `Quot.sound`. The [kernel log](https://github.com/Kohze/weighted-gal-sums-prime-distributions/blob/v1.0.0/evidence/kernel.txt) records the replay of all eight modules by `leanchecker` with Mathlib as an imported dependency.

| File | Named Lean reports | Scope |
| --- | ---: | --- |
| [MovingDisk.lean](https://github.com/Kohze/weighted-gal-sums-prime-distributions/blob/v1.0.0/lean/MovingDisk.lean) | 7 | Node margin, disk identity, product decay, limit, vanishing from the contour estimate |
| [OrderProfile.lean](https://github.com/Kohze/weighted-gal-sums-prime-distributions/blob/v1.0.0/lean/OrderProfile.lean) | 6 | Scalar optimum, unique parameter, quantitative stability and convergence of near-minimizers |
| [PrimeCharacter.lean](https://github.com/Kohze/weighted-gal-sums-prime-distributions/blob/v1.0.0/lean/PrimeCharacter.lean) | 7 | Character identities, finite moment error, matched bins and frequencies |
| [PrimeTransfer.lean](https://github.com/Kohze/weighted-gal-sums-prime-distributions/blob/v1.0.0/lean/PrimeTransfer.lean) | 4 | Finite summation by parts and removal of the logarithmic weight |
| [Recovery.lean](https://github.com/Kohze/weighted-gal-sums-prime-distributions/blob/v1.0.0/lean/Recovery.lean) | 8 | Density monotonicity, nonvanishing criterion, translation recovery and three-site product identities |
| [ScaleAverage.lean](https://github.com/Kohze/weighted-gal-sums-prime-distributions/blob/v1.0.0/lean/ScaleAverage.lean) | 4 | Marginal coefficient limit, oriented integral identity, boundary estimates |
| [SharpComparison.lean](https://github.com/Kohze/weighted-gal-sums-prime-distributions/blob/v1.0.0/lean/SharpComparison.lean) | 5 | Three-group weights, partial discrepancy, affine cancellation, error bound and balancing |
| [TensorSupport.lean](https://github.com/Kohze/weighted-gal-sums-prime-distributions/blob/v1.0.0/lean/TensorSupport.lean) | 15 | Binary entropy comparison, Jensen cost, arbitrary finite tensor trees and support penalty |
The principal theorems depend on the written proofs. Formal coverage excludes the full contour and compactness arguments, the complete Euler product optimization and the transfer to actual heights. The numerical tests check finite examples. Section 9.4 of *Prime moments and sharp multiplicative resonance* discusses a conditional input from [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). These modules use no gln imports. We have not audited its foundations or full build.

## Reproduce the checks

Extract the [source archive](https://github.com/Kohze/weighted-gal-sums-prime-distributions/releases/download/v1.0.0/Weighted-Gal-Sums-and-Prime-Distributions-source.zip) and run the commands from its top-level folder with Python assertions enabled. Start with the [manifest check](https://github.com/Kohze/weighted-gal-sums-prime-distributions/blob/v1.0.0/verify.py) before rebuilding anything. It verifies the distributed bytes and the recorded reports. The [replay script](https://github.com/Kohze/weighted-gal-sums-prime-distributions/blob/v1.0.0/checks/replay.py) rewrites the [evidence files](https://github.com/Kohze/weighted-gal-sums-prime-distributions/tree/v1.0.0/evidence), and timestamps, line endings and floating-point results can vary.

```sh
python -B verify.py
python -B checks/replay.py --skip-lean
```

The second command runs the numerical checks with Python and Node.js. The tested versions were Python 3.11.5 and Node.js 24.12.0. Compare the outputs for [selected examples](https://github.com/Kohze/weighted-gal-sums-prime-distributions/blob/v1.0.0/evidence/numerical.json), [extensions](https://github.com/Kohze/weighted-gal-sums-prime-distributions/blob/v1.0.0/evidence/extensions.json) and [additional checks](https://github.com/Kohze/weighted-gal-sums-prime-distributions/blob/v1.0.0/evidence/review.json).

For the numerical checks and the full Lean replay, use Git, Lean 4.34.1 through elan and a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) with dependencies under `.lake/packages`. Replace `PATH_TO_BUILT_MATHLIB` with the checkout directory.

```sh
python -B checks/replay.py --mathlib PATH_TO_BUILT_MATHLIB
```

The script checks the revision, compiles the modules with warnings treated as errors, checks the axiom lists and runs `leanchecker --verbose PrimeDrafts` in a temporary directory.

## Build the paper

Use pdfLaTeX with the packages listed in the [preamble](https://github.com/Kohze/weighted-gal-sums-prime-distributions/blob/v1.0.0/Weighted-Gal-Sums-and-Prime-Distributions.tex), including newtx and microtype. Run the following command three times to resolve cross-references.

```sh
pdflatex -interaction=nonstopmode -halt-on-error Weighted-Gal-Sums-and-Prime-Distributions.tex
```

## Generative AI disclosure

OpenAI Codex contributed substantially to source discovery, literature synthesis and mathematical exposition. Its contributions also included developing and checking proofs, writing Lean formalizations, and designing and running numerical experiments. The main theorems rely on written arguments and await independent review.
