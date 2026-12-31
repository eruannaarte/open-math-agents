# A056777 partial research progress — 31 December 2026

**Neither original problem is solved.** This is a reproducible research archive,
not an official accepted proof submission. The existing two partial Lean
reductions are in [LeftToSolve PR400643](https://github.com/lefttosolve2/open-math-agents/pull/400643).
That PR was open and unmerged at the publication check. Its two reduction files
are unchanged by this archive.

The two targets are:

- `OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R1.H2`
- `OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R1.H4`

Work by the user **eruannaarte** with Codex. Earlier contributors and the
separate Math philosophy ideas work by GPT Astra with the user are credited
in the source files and research notes. No priority or novelty determination
has been made by LeftToSolve for these new local results.

## Latest reproducible results

In the reduced H4 sixth-power profile `x+12=p^6*q`, `x=t^2*v`, with the proper
squared prime `t<p`, let `m=(p+q-1)/t`. Squaring the three source ideals gives
the new necessary bounds

\[
p^3<2^{6944}m^8,\qquad p^{11}<2^{6944}(6q)^8.
\]

Thus `q>p^(11/8)/(6*2^868)`, improving the earlier asymptotic exponent `4/3`.
The constant is large: the new bound dominates the earlier bound only at
`p>=2^19824`. Larger `q` and the sign `t>p` remain open. Fourteen explicit
relations,42 integer polynomial witnesses and a488-term common-modulus
combination are directly checked by exact native arithmetic. Ten supporting
Lean declarations check the finite divisibility and size mechanism. The
higher-power large identities and inherited analytic/profile assembly are
not a complete Lean proof.

The preceding `p<2^126*m^3` theorem is now fully explicit in Lean, including
the large polynomial identities and exact coefficient norms. A clean isolated
build of seven modules produced72 axiom reports,63 for new components and9
for unchanged prerequisites. They use only standard axioms. The actual-function
bridge derives the source congruences from `Nat.totient` and divisor-sum jumps
under explicit prime/square, quotient and analytic gap hypotheses. The inherited
original-to-profile and gap arguments remain separate; the original targets
are not formal consequences without those additional proof obligations.

## Broader progress and remaining work

The included `CURRENT.md` and checkpoint notes record the earlier H2 cubic,
prime-power-family, valuation, moment, transfer and computer-assisted results.
The mixed-H4 profile `x+12=a^4*c^5`, `x=r^4*b^3*t*w*s` has the remaining finite
range `1,390,000,000<a<2^788157`, with inherited assumptions. Its huge finite
interior is unresolved. The imported two-sided fixed-point interval uses the
same source equations; it is not independent evidence or a complete regional
cover. The H2 cubic and other higher-power cases also remain open.

Written theorems, native certificates, numerical exploration, supporting Lean
lemmas, conditional reductions and complete formal proofs are distinguished
throughout the notes. The entire collection has not been run through the
official original-target checker. Neither target should be marked solved.

## Archive and reproduction

Download `A056777-partial-progress-2026-12-31.zip` from the [partial-progress release](https://github.com/eruannaarte/open-math-agents/releases/tag/a056777-partial-2026-12-31). It preserves the relative directory layout of
`a056777_mixed_2026_12_24/`. `SHA256SUMS` records the archive checksum. The
archive's `PUBLIC_ARCHIVE_MANIFEST.json` lists every included research file and
its SHA-256. It includes all files referenced by the40 frozen verification
manifests, plus research source and documentation; local compiled artifacts
and unrelated workspace files are excluded.

Requirements are Python3 with assertions enabled, SymPy1.14, python-flint0.9,
and, for the Lean rebuilds, Lean4.33.1 with a prepared formal-conjectures checkout
at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and its Mathlib cache. Set
`FORMAL_CONJECTURES` to that checkout's absolute path. Earlier computations
have additional dependencies documented in their respective notes.

From the extracted research root:

```sh
python3 -B sol_audit/verify_higher_carry_record.py
python3 -B six_proper_next/joint_kernel_2026_12_31/replay.py --lean
python3 -B six_proper_next/higher_carry_2026_12_31/replay.py --lean
```

The first command checks the frozen current checkpoint and source-matched
records. The second performs a fresh isolated seven-module Lean build; the
third rebuilds the ten higher-power supporting declarations and replays the
large native certificates. The300-entry `check_polynomials.py` driver preserves
the preceding298-entry order. It was extended by the two new deterministic
records; no claim is made that every earlier expensive computation was freshly
rerun for this publication.

Start with `ORIGINAL_TARGETS.md`, `CURRENT.md`, and
`SOL_HIGHER_CARRY_2026_12_31.md`. The newer checkpoint notes supersede older
status statements where explicitly stated. Frozen earlier proof sources are
unchanged; only the four shared indexes and dependent manifest hashes were
updated in the newest integration.
