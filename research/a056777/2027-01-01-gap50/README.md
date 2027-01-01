# A056777 partial progress: a gap of at least 50

Neither original LeftToSolve target is solved. This focused companion supplies
a reproducible conditional Lean theorem for the H4 sixth-power negative
three-tail branch. It leaves the existing reduction PR400643 unchanged and
requests no solved status, points, or acceptance of an original target.

For natural p,q,t,A,m,V, `NegativeGapAllM.actual_number_profile` proves A≥50
from precisely these hypotheses:

```text
t is prime, t>500000, A is even, A≥2, A<m, A<t, m is odd,
p=t+A, p+q=mt+1, q²<t³, t²V+12=p⁶q.
```

The theorem derives its first number carry, full squared-number carry and
centered bound on m internally. It uses 24 existing certified factorizations;
each of the twelve possible large prime factors forces m into a residue above
the centered bound. Thus the earlier exclusion at m≤49 now covers all m for
these small gaps. The inherited conditions A<m, A<t, parity, the prime floor
and sharp separation remain explicit inputs. Their derivation from the
complete original H4 statement is not included as a finished original proof.
The unbounded A≥50 branch remains open.

The seven bundled Lean sources are byte-identical to accepted research
sources. Three recent public declarations compose 86 earlier prerequisite
reports; the portable verifier rebuilds all 89 reports freshly in isolation.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed. No `sorry`,
native evaluation or custom axiom is used by these proofs.

Prepare formal-conjectures revision
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its Mathlib cache and Lean4.33.1,
then run:

```sh
python3 -B verify.py --project /absolute/path/to/formal-conjectures --log fresh-check.txt
```

The verifier uses only the Python standard library. `source_manifest.json`
records hashes and original research paths. The saved build log is evidence
of the stated conditional theorem, not an official complete-original check.

Work by eruannaarte with Codex. The parent reductions are credited to
[@galkatz373 in PR118303](https://github.com/lefttosolve2/open-math-agents/pull/118303);
earlier A056777 reduction methods by @para1lel and other contributors are
credited in [PR400643](https://github.com/lefttosolve2/open-math-agents/pull/400643)
and the [previous public research guide](https://github.com/eruannaarte/open-math-agents/blob/0826dd08bb5cb59f3c32ed5cb953ee4c761b09cd/research/a056777/2026-12-31/README.md). The new
conditional finite composition and its prerequisite lemmas are local research
results; no LeftToSolve novelty determination is asserted. The original
formal-conjectures statements use Apache-2.0. This companion is published under
the [repository's Apache-2.0 license](https://github.com/eruannaarte/open-math-agents/blob/0826dd08bb5cb59f3c32ed5cb953ee4c761b09cd/LICENSE).
It does not change the original statements or claim a proof of either target.
