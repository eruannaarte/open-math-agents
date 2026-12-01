# A056777 work branch (not for merge)

A scratch branch of this fork for work on the open steps of
`OeisA56777.comesFromPrimeQuadruple_of_a`. Nothing in `wip/` is a submission. Submissions are
single-file pull requests made separately, from branches named `oma/<id>`.

## Files

| File | What it is |
|---|---|
| `OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H4.R1.lean` | Reduction of step R1.H1.R1.H4: proves the prime-power branch, leaves the two-prime branch as H1, H2, H3. `tools/check.sh` verdict `accepted` on 2026-12-01 (see the `.verdict.json` next to it). Not filed. |
| `OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4.R1.lean` | The twin for step R2.H1.R1.H4 (`5 ≤ e`, `4 ≤ a + b`): same prime-power argument, two-prime branch left as H1 (`p * q^b`, `3 ≤ b`), H2 (`p^a * q`, `3 ≤ a`), H3 (both exponents at least two). `tools/check.sh` verdict `accepted` on 2026-12-01. Not filed. |
| `OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H3.R1.lean` | Reduction of step R1.H1.R1.H3: proves the case `n = p^a` and every case where `n + 12` has at most two distinct primes (all of T'), leaves `n = p^a q^b` against three or more primes as H1 (`p * q^b`), H2 (`p^a * q`), H3 (both exponents at least two). `tools/check.sh` verdict `accepted` on 2026-12-01. Not filed. |
| `OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H3.R1.lean` | The twin for step R2.H1.R1.H3 (at least four prime factors on each side, five on one): same lemma block and same proof, hypotheses H1 (`p * q^b`, `3 ≤ b`), H2 (`p^a * q`, `3 ≤ a`), H3 (both exponents at least two), each with the step's bounds on `n + 12` kept. `tools/check.sh` verdict `accepted` on 2026-12-01. Not filed. |
| `TWO_LENSES_2026-12-01.md` | The reformulation (shared cototient and aliquot sum), the H4 reductions, and the plan for the "two primes on both sides" target. Start here. |
| `T_PRIME.md` | Complete paper proof of T' (no odd `n` with `A n`, at most two distinct primes and at least three prime factors on each side), with the case lemmas stated for formalization and the search results. |
| `scripts/` | Checks for `T_PRIME.md`: `tprime_identities.py` (sympy), `tprime_cases.py` (plain Python), `tprime_search.c` (exhaustive search; `gcc -O2 -o tprime_search tprime_search.c -lm`). |
| `TREE_SCAN_2026-11-30.md` | Earlier scan of the reduction tree. |
| `H2_NOTES.md` | Why the shape r^2 s^2 t of #142820 is stuck. |
| `STATUS.md` | What has been checked and what is next. Keep it current. |
| `<id>.verdict.json` | Output of `tools/check.sh` for `<id>.lean`, as checked in the same commit. |

## Checking a file

The checker wants the file at its real path, so copy it into the working tree, check, and remove it:

    cp wip/a56777/<id>.lean reductions/<id>.lean          # or proofs/<id>.lean for a step proof
    python3 -I tools/lint.py reductions/<id>.lean data/catalog.json
    OMA_FC=<formal-conjectures checkout> tools/check.sh reductions/<id>.lean verdict.json
    rm reductions/<id>.lean

`tools/check.sh` needs a formal-conjectures checkout at the commit named in `data/catalog.json`
(`meta.upstreamCommit`) with the Mathlib cache (`lake exe cache get`); `tools/oma.sh setup` shows the
steps. A verdict of `accepted` means the kernel accepted it and the axioms are the standard three.

## Lint rules for a reduction file (tools/lint.py)

* `namespace OMA.R_<id with every non-alphanumeric character as _>` ... `end` of the same name.
* 2 to 4 definitions `def H1 : Prop := ...`, numbered from 1, each at most 2000 characters, none
  trivially true or false, none mentioning `main`, another `H<k>`, or the target.
* Only the H definitions may be `def`s; lemmas and theorems are fine.
* Exactly one `theorem main : H1 → H2 → ... → <target> := ...`, where the target of a reduction of
  step `X.R<n>.H<k>` is written `OMA.R_<X.R<n>>.H<k>`.
* Do not `open` the parent reduction's namespace.
* The only import is the parent reduction's module, `OMAReductions.R_<parent id>`.

## Lean notes that saved time before

* Do not rely on `omega` for facts about `p ^ e` with a variable exponent: rewrite with the equation first.
* Work in `ℤ` for the polynomial identities: cast the natural-number facts with
  `congrArg (fun x : ℕ => (x : ℤ))` and `push_cast`, then `linear_combination` / `nlinarith`.
* The lemmas `sigma_prime_pow_geom`, `sigma_totient_prime_pow`, `sigma_totient_le_sq`, `deficit` and
  `two_primes` in the draft compiled in the filed proof of step R1.H2.R1.H3
  (branch `oma/OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R1.H3` of this fork).
  `no_shift_three_power` and `main` of the R1.H1.R1.H4 reduction compiled on 2026-12-01 as well.
* Small totient or sigma values: `decide` works (formal-conjectures uses it for `A 65`).
