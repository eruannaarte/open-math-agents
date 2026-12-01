# Status

Last update: 2026-12-01, cloud session (tasks 1 and 2 done; T' proved on paper; Lean file for it in progress).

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
3. T' (`TWO_LENSES_2026-12-01.md`, section 4).
   a. (done) Paper proof, complete: `T_PRIME.md`; scripts in `scripts/`.
   b. (in progress) Lean reduction of step R1.H1.R1.H3,
      `OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H3.R1.lean`.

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

Task 3a. `T_PRIME.md` holds the complete paper argument for T'; no case is left open. The cases
that were "TO DO" in `TWO_LENSES_2026-12-01.md`, section 4, close as follows:

* shared prime 3: the cototient equation and `m = n + 12` give `V = U - 2`, which leaves one
  family (`n = 3^a q`, `m = 3 (q+2)^2`, `3^(a-1) = q + 4`); it satisfies the phi condition and
  fails the sigma condition;
* `b >= 2, d = 1` and its mirror image: no finite analysis is needed. With the smaller prime
  simple, the shared value `E = sigma + phi - 2N` gives `k = 1` and then a negative prime; with
  both primes repeated, the position of the third prime forces a perfect square on one side
  only, which the parity of sigma excludes;
* `b = d = 1`: `E` together with `m = n + 12` bounds the exponents to (2,2), (3,2), (2,3), and
  each of those is a one-line contradiction.

Checks: `scripts/tprime_identities.py` (all identities, symbolic), `scripts/tprime_cases.py`
(each case lemma and each inequality of the proofs, brute force), `scripts/tprime_search.c`
(exhaustive: below `10^11` there are 8158978 pairs of the right shape, 2 with the phi condition,
both from the family above, none with both conditions).

No claim of the earlier notes turned out false. Two statements needed a hypothesis made
explicit, both recorded in `T_PRIME.md`: the prime-power case uses that `p` is odd
(`p = 18, X = 528` solves the pair of equations), and the `E` argument uses that `k` is odd.

Task 3b, so far. The integer case lemmas of `T_PRIME.md`, section 7 (S-i, E1, SQ, S-iv, N, A)
compile in a scratch file against the pinned formal-conjectures. They are not yet assembled into
a reduction file, and nothing about R1.H1.R1.H3.R1 has been through `tools/check.sh`.
