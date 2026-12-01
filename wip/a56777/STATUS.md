# Status

Last update: 2026-12-01, 21:20 UTC. All four Lean files are accepted by `tools/check.sh`; T' is proved on paper and in Lean.
All four were filed on 2026-12-01 at 21:16 UTC in one batch pull request, lefttosolve2/open-math-agents#174257 (sent from the owner's other session, not from the cloud session).

## Filed already (do not refile)

* #142820: reduction R2.H2.R1.H3.R1 (open, CI passed).
* #164119: proof of R1.H2.R1.H3. #164338: proof of R1.H2.R1.H1. Both open.
* #174257: batch pull request with the four reductions of this folder (R1.H1.R1.H3.R1,
  R1.H1.R1.H4.R1, R2.H1.R1.H3.R1, R2.H1.R1.H4.R1), byte-identical to the files here at commit
  8fbd5993cd. Open. Do not open single pull requests for these files.

## Lean files in this folder

| File | Verdict of `tools/check.sh` | Verdict file |
|---|---|---|
| `OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H4.R1.lean` | `accepted` (2026-12-01) | `OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H4.R1.verdict.json` |
| `OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4.R1.lean` | `accepted` (2026-12-01) | `OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4.R1.verdict.json` |
| `OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H3.R1.lean` | `accepted` (2026-12-01) | `OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H3.R1.verdict.json` |
| `OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H3.R1.lean` | `accepted` (2026-12-01) | `OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H3.R1.verdict.json` |

The four files were filed as #174257 (see above), after the owner had seen them. Nothing else
here has been filed.

## Done in the cloud session of 2026-12-01

1. Compiled the draft reduction R1.H1.R1.H4.R1 (accepted).
2. Twin for step R2.H1.R1.H4, `OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H4.R1.lean`
   (accepted).
3. T' (`TWO_LENSES_2026-12-01.md`, section 4).
   a. Paper proof, complete: `T_PRIME.md`; scripts in `scripts/`.
   b. Lean reduction of step R1.H1.R1.H3,
      `OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H3.R1.lean` (accepted): all of T' is
      proved in it.
4. On the owner's go-ahead: the twin of 3b for step R2.H1.R1.H3,
   `OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H3.R1.lean` (accepted).

## What is next

* Wait for the batch job's verdict on #174257 (one comment lists every file). When it was sent,
  nobody else had a pull request on steps R1.H1.R1.H3, R1.H1.R1.H4, R2.H1.R1.H3 or R2.H1.R1.H4.
  If a file is rejected, fix it here; it is sent again from the other session.
* The hypotheses H1 to H3 of the four reductions become steps only when the reductions are on
  upstream main. Nothing for them may be filed before that.
* Open after these four files: two distinct primes on one side against three or more on the
  other. That is H1, H2, H3 of each of the four reductions. `TWO_LENSES_2026-12-01.md`,
  section 5, says why this is hard.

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

Credit lines. All four Lean files now carry the same credit line, the handle followed by
`(agent: Claude Code)`. The files written in this session had it from the start, because the
session that wrote them may not put a model identifier into pushed files; that restriction comes
from the cloud session's own instructions, not from Left to Solve. The owner decided on
2026-12-01 to leave it so and to bring the R1.H4 file, which had been drafted with agent and
model, in line. That one comment line was changed and the file was checked again: `accepted`,
and the committed verdict file is from that check.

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

Task 3b. `OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H3.R1.lean` (about 1500 lines) is a
reduction of step R1.H1.R1.H3. Verdict: `accepted` ("kernel accepted; axioms within propext,
Classical.choice, Quot.sound"), no warnings, 37 seconds.

What it proves, with no part of T' left as a hypothesis:

* `n = p^e` (`e >= 3`) against any `n + 12` with at least three prime factors;
* `n = p^a q^b` against `n + 12` a prime power;
* `n = p^a q^b` against `n + 12 = r^c s^d`: the shared prime 3 and the four cases with four
  distinct primes of `T_PRIME.md`, section 5.

What it leaves, as its three hypotheses: `n = p^a q^b` with `n + 12` having at least three
distinct prime factors, split into H1 `n = p * q ^ b` (`2 <= b`), H2 `n = p ^ a * q` (`2 <= a`),
H3 `n = p ^ a * q ^ b` (`2 <= a`, `2 <= b`). Each keeps `Odd n`, `A n` and the odd-exponent
assumption on `n + 12` (H3 also the one on `n`), states the case as
`3 <= (n + 12).primeFactors.card`, and carries four facts that the file proves for this case:
`8 | (n + 12).totient`, `n.totient % 8 = 4`, `p % 4 = 3` and `q % 4 = 3`. The assumptions of
the step that follow from the stated shape or from the case condition
(`n.primeFactors.card <= 2`, the two length bounds, the squarefree disjunction, and in H1, H2
the odd-exponent assumption on `n`) are not repeated.

The integer lemmas in the file are the ones of `T_PRIME.md`, section 7, under the names
`case_i`, `case_E`, `case_SQ`, `case_iv_gt`, `case_N1` to `case_N3`, `case_A`. One difference
from the paper: `case_A` assumes `p != 15` instead of `p >= 17`, because `(15, 267, 39, 103)`
solves the two equations; a prime above 13 is at least 17 either way.

After the last commit all three files were checked once more from the committed tree: three
times `accepted`, and each fresh verdict equals the committed verdict file in every field except
the log (which holds a random marker).

Not done, and not attempted: nothing is filed; the hypotheses H1 to H3 of this reduction and
those of the two H4 reductions (two primes against three or more) are open.

Task 4 (owner's go-ahead after the first report). `OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H3.R1.lean`
is the twin of the H3 reduction for step R2.H1.R1.H3 (the same step with at least four prime
factors on each side and five on one). The lemma block is identical to the one in the R1 file;
only the header, the three hypotheses and `main` differ. `main` reads the exponent sum off the
number of prime factors of `n` to get the sharper bounds.

Hypotheses: H1 `n = p * q ^ b` with `3 <= b`, H2 `n = p ^ a * q` with `3 <= a`, H3
`n = p ^ a * q ^ b` with `2 <= a`, `2 <= b`. Besides what the R1 hypotheses carry, each keeps
the two assumptions of this step that the shape does not imply:
`4 <= (n + 12).primeFactorsList.length` and the alternative
`5 <= n.primeFactorsList.length` or `5 <= (n + 12).primeFactorsList.length`.

Verdict: `accepted`, no warnings. It was checked twice. The first run came after the machine
had been idle: the checker's selective staging step ran into its 60-second limit, the checker
fell back to copying every merged reduction and statement into the formal-conjectures checkout,
and the run took 590 seconds. The second run took the normal path in 33 seconds. Both runs
accepted the file; the committed verdict file is from the second.
