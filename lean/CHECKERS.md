# Reproducing the external proof checks

## Install the reference tools

Use Git, Python 3.10 or later, and the **official Lean 4.37.0 release**. The recorded run used 64-bit Windows. The release includes `lake`, `lean`, `leanchecker`, `leanexport`, `lean4lean` and `nanoda_bin`. No separate checkout of either external checker is needed.

With [Elan](https://github.com/leanprover/elan#installation), run the following from the directory containing `lean-toolchain` and `lakefile.toml`:

```text
elan toolchain install leanprover/lean4:v4.37.0
lake env lean --version
```

Alternatively, download the [Windows x86-64 ZIP](https://github.com/leanprover/lean4/releases/download/v4.37.0/lean-4.37.0-windows.zip) from the [Lean 4.37.0 release](https://github.com/leanprover/lean4/releases/tag/v4.37.0). Extract the complete distribution, put its `bin` directory first on `PATH` for this shell and run `lake env lean --version`. The release commit is `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. Keep the supplement's `lake-manifest.json`; it pins Mathlib to `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.

## Identify the external checkers

The [release build recipe](https://github.com/leanprover/lean4/blob/8ace68f13a4e75a6379035dc8cb6366221ca8c1d/src/CMakeLists.txt#L1046-L1086) selects these sources:

- **Lean4Lean** (`lean4lean`): [Kha/lean4lean, commit `456abe5015fc8f54ea595561fc39523d7733c93f`](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f), tag `lean4-bundle-4.35`. This tag does not select the proof project's Lean version. The release also applies a [linker adjustment](https://github.com/leanprover/lean4/blob/8ace68f13a4e75a6379035dc8cb6366221ca8c1d/script/lean4lean-minimal-init.sh).
- **Nanoda** (`nanoda_bin`): [ammkrn/nanoda_lib, version 0.4.31, commit `8de7e0c4ed3052745a7f8725164efd9e76d84c56`](https://github.com/ammkrn/nanoda_lib/blob/8de7e0c4ed3052745a7f8725164efd9e76d84c56/Cargo.toml). The release builds with `cargo build --release --locked`.

Check which binaries Lake actually resolves:

```text
lake env python -X utf8 -c "from pathlib import Path; from hashlib import sha256; from shutil import which; print([(e,sha256(Path(which(e)).read_bytes()).hexdigest()) for e in ('lean4lean','nanoda_bin')])"
```

The SHA-256 values below apply only to the Windows x86-64 release binaries. Other platforms and local source builds can have different hashes.

| Executable | SHA-256 |
|---|---|
| `lean4lean.exe` | `9b5772677480b7b54802d96f3d27bdca01bd7e5db1144063239cbb5fa575a48d` |
| `nanoda_bin.exe` | `ac14def6f26ff4d8a3e3ddae79f638bb8e92037658b73d68c1a6239db6c0c6e8` |

If a checker is missing or a reference binary does not match, check the selected toolchain and `PATH` before proceeding. Do not substitute the latest checker from a development branch.

## Run the checks

```text
lake exe cache get
python -X utf8 verify.py
```

The first command downloads dependency build artifacts. The driver runs the Lean kernel replay, audits the named statements and their axiom dependencies, and passes a single `leanexport` file to `lean4lean --import` and to `nanoda_bin` with `nanoda.json` and the export on standard input. Use the export interface, not direct `.olean` loading across builds. The expected last line is:

```text
PASS: Lean kernel replay, axiom audit, Lean4Lean and Nanoda.
```

`verification.txt` is the original run, not a substitute for a fresh check. The checkers count declarations differently. The relevant comparison is acceptance of the same named proof closures, not equality of their internal counts.
