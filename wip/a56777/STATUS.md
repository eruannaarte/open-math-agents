# Status

Last update: 2026-12-01, cloud session (tasks 1 and 2 done).

## Filed already (do not refile)

* #142820: reduction R2.H2.R1.H3.R1 (open, CI passed).
* #164119: proof of R1.H2.R1.H3. #164338: proof of R1.H2.R1.H1. Both open.

## Lean files in this folder

| File | Verdict of `tools/check.sh` | Verdict file |
|---|---|---|
| `OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H4.R1.lean` | `accepted` (2026-12-01) | `OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H4.R1.verdict.json` |
| `OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4.R1.lean` | `accepted` (2026-12-01) | `OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4.R1.verdict.json` |
| `OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H3.R1.lean` | not written yet | none |

Nothing here has been filed. Filing is done elsewhere, after the owner has seen the files.

## Next, in order

1. (done) Compile the draft reduction R1.H1.R1.H4.R1.
2. (done) Twin for step R2.H1.R1.H4 as `OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4.R1.lean`.
3. The target T' of `TWO_LENSES_2026-12-01.md`, section 4: finish the remaining cases on paper
   first (`T_PRIME.md`, scripts in `scripts/`), then formalize as a reduction of step R1.H1.R1.H3.

## Log

### 2026-12-01, cloud session

Setup. elan 4.5.0; Lean toolchain `leanprover/lean4:v4.33.1`; formal-conjectures at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` (the commit in `data/catalog.json`); Mathlib cache
complete (8690 files). Two things failed on the first try and are recorded here in case they
come back:

* `elan` could not download the toolchain: `error: error during download ... [7] Could not
  connect to server (CONNECT tunnel failed, response 403)` (host `releases.lean-lang.org`).
  Worked around by taking `lean-4.33.1-linux.tar.zst` from the GitHub release of
  `leanprover/lean4` and unpacking it into `~/.elan/toolchains/leanprover--lean4---v4.33.1`.
* The first `lake exe cache get` ended with `253 download(s) failed`, each of the form
  `/root/.cache/mathlib/<hash>.ltar.part: Transfer failed (error code: 0): CONNECT tunnel
  failed, response 403` (host `lakecache.blob.core.windows.net`); the other 8437 files arrived.
  The session's network policy was "limited" when the session started and showed
  "unrestricted" a few minutes later; a second `lake exe cache get` then fetched the missing
  253 files. Mathlib was not built from source.

Task 1. `OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H4.R1.lean` compiled as drafted:
`no_shift_three_power` and `main` needed no repair. The only change is the removal of one line,
`norm_num at hdef` in `no_shift_three_power`, which the unused-tactic linter reported as doing
nothing. The statements of H1, H2, H3 are unchanged. Verdict after the change: `accepted`
("kernel accepted; axioms within propext, Classical.choice, Quot.sound"), no warnings in the log.
A first check of the dependencies takes about four minutes here, a recheck about half a minute.

Task 2. `OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4.R1.lean` is the twin for step
R2.H1.R1.H4. The lemma block is the same as in the R1 file. The hypotheses keep the step's
assumption list (`4 ≤ n.primeFactorsList.length`, the `5 ≤ ...` disjunction, `8 ∣ n.totient`,
`(n + 12).totient % 8 = 4`, one odd-exponent prime of `n`) and split the two-prime branch into
H1 `n + 12 = p * q ^ b` with `3 ≤ b`, H2 `n + 12 = p ^ a * q` with `3 ≤ a`, and H3
`n + 12 = p ^ a * q ^ b` with `2 ≤ a`, `2 ≤ b` (the step's `4 ≤ a + b` gives exactly these
bounds). Verdict: `accepted` on the first check, no warnings; the check took 142 seconds
(the R2 parent chain had to be built).

Credit lines. The R1 file keeps the credit line it was drafted with. The files written in this
session name the handle and the agent in their credit line and leave the model out (the session
that wrote them may not put a model identifier into pushed files). Add it before filing if the
credit line should carry it; the comment does not affect the check.
