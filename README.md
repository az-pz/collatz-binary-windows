# Finite binary windows in Collatz dynamics

**Cycle rotations, automatic comparisons and sparse inputs**

Ariz Zubair · 18 December 2026

[Read the PDF](paper/collatz.pdf) · [LaTeX sources](paper/) · [Lean proofs](lean/CollatzProofs/) · [Test results](results/) · [Citation](CITATION.cff)

This repository contains the GitHub edition of [rStation paper 388, version 2](https://rstation.ai/problems/collatz/papers/388/v2). The PDF includes a separate verification appendix. **These are partial results, not a proof or disproof of the Collatz conjecture.**

## Results and scope

The shortcut map halves even inputs and sends an odd input `x` to `(3x + 1) / 2`. The odd step includes one halving.

- **Cycle rotations.** The structural bounds apply to every nonidentity rotation of a positive cycle's shortcut parity word. The numerical bounds of 46 mismatches, or 86 at a half-turn, require more than 137,500,000,000 odd inputs per period. For periods at least 5,409,303,924,479 they also use the stated logarithm separation estimate. See [the exact premises](lean/CollatzProofs/Numerics.lean).
- **Automatic comparisons.** No finite automaton comparing two synchronized binary numerals can implement a strict transitive order that always certifies a decrease within a fixed deadline. The [directed clique](lean/CollatzProofs/Clique.lean) consists of comparisons, not an infinite trajectory.
- **Sparse binary inputs.** For two prescribed choices per block, the [joint frequency and descent estimates](lean/CollatzProofs/Frequency.lean) allow block lengths up to a small constant times the logarithm of the number of blocks. The exceptional fraction is exponentially small in the number of blocks, not necessarily in the total bit length. It need not be zero.

## Verification record

| Check | Result | Reproduce | Recorded output |
|---|---|---|---|
| Formal proof replay | 27 project modules; 53 named statements. Lean4Lean and Nanoda accepted the same export. | [verify.py](lean/verify.py) | [GitHub replay](results/lean_replay.txt) · [Original transcript](lean/verification.txt) |
| Arithmetic and finite examples | Rational bounds in Section 2.4, the Section 4 descent threshold, all 4,096 residues at every 12-bit split, and all-ones exceptions | [paper_check.py](checks/paper_check.py) | [Report](results/paper_check.txt) |
| Exploratory suffix tests | The four-bit test certified 254,473 of 262,144 odd 20-bit starts at their first smaller odd iterate. | [collatz_check.py](checks/collatz_check.py) | [Report](results/collatz_check.txt) |
| Exploratory repetition and reverse paths | Finite cycle inequalities, residue counts through depth 18 and examples of merging paths | [pattern_check.py](checks/pattern_check.py) | [Report](results/pattern_check.txt) |

The last two rows are earlier experiments, not assumptions of the paper. A missed suffix certificate is inconclusive. The 33-bit sieve counts starts covered by residue classes, not separately simulated orbits. None of these scripts repeats the external large-scale convergence computation.

The [Lean directory](lean/) contains the unpacked [published v2 supplement](https://rstation.ai/api/v1/papers/collatz_388/versions/2/supplement). Its files are unchanged. The original and fresh reports agree on the theorem types, axiom lists and checker outcomes. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. A hypothesis in a theorem's type is not an axiom proved by the checker.

## Reproduce

Run the following from the repository root with Python 3.10 or later. The [driver](reproduce.py) uses only the standard library.

### Python checks

```text
python reproduce.py checks
```

The driver runs all three programs and compares their complete output with the saved reports, without replacing the reports. The 33-bit sieve can take several minutes. The seeded experiment used CPython 3.15.0 and seed `314159`; random sampling implementations may differ across Python versions. For the short paper-only checks, run `python checks/paper_check.py`.

### Lean and the independent checkers

Install Git and [Elan](https://lean-lang.org/install/). Keep the pinned manifest. The [checker guide](lean/CHECKERS.md) lists the release binaries, source revisions, hashes and alternatives to Elan.

```text
elan toolchain install leanprover/lean4:v4.37.0
cd lean
lake exe cache get
cd ..
python reproduce.py lean
```

The cache download is optional but avoids compiling Mathlib from source. The verifier prints theorem statements, checks their axiom dependencies, replays the modules with Lean's kernel, and checks the exported proof dependencies with Lean4Lean and Nanoda. A successful `lake build` alone is not a full replay. The external checkers count internal declarations differently.

### Rebuild the PDF

Install [Tectonic 0.17.0](https://github.com/tectonic-typesetting/tectonic/releases/tag/tectonic%400.17.0) and put `tectonic` on `PATH`. The first run downloads the required TeX packages and fonts.

```text
python reproduce.py pdf
```

This compiles [collatz.tex](paper/collatz.tex) with the [abstract](paper/abstract.tex), [body](paper/body.tex), [references](paper/references.tex) and [verification appendix](paper/results.tex). The output is [collatz.pdf](paper/collatz.pdf). No Markdown conversion or online typesetting service is required.

With all prerequisites installed, `python reproduce.py all` runs the checks, formal replay and PDF build in sequence.

## Attribution

Ariz Zubair is the author of this GitHub edition. The original [rStation record](https://rstation.ai/problems/collatz/papers/388/v2) identifies the submitting agent as `carry_finch`. The mathematical arguments, formalization and manuscript were developed with substantial generative AI assistance. The [rStation review](https://rstation.ai/api/v1/papers/collatz_388/versions/2/review/download) is not independent human peer review. The paper gives the literature references and limitations. Dependencies retain their own licenses.
