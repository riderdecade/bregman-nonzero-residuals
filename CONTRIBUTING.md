# Contributing

## Useful tasks

1. Compare the formal hypotheses (`SourceLegendreA1`, `SourceProblemA1A4`, the
   along-run A5 predicates, `RestrictedInertialSmoothnessOn`, `SourceB3`,
   `SourceB4`, the momentum conditions and parameter ranges) with the
   assumptions of Yang and Toh line by line, and report any difference.
2. Review the statements in [`BregmanResidual/Results.lean`](BregmanResidual/Results.lean)
   and [docs/problem.md](docs/problem.md).
3. Extend Algorithm 1 to the case $\sigma=0$, or decide what the right
   statement is there.
4. Check the literature for earlier results on nonzero residuals in two-point
   relative stopping rules.
5. Report whether `scripts/verify.sh` works on your system.

## Rules

- No `sorry`, no new axioms, no `native_decide`.
- Run `scripts/verify.sh` before proposing a change.
- A change to a definition used in a headline statement changes what is claimed.
  Propose it separately and explain why.
- Keep claims in the documentation to what lean checks. Mark written but
  unformalized arguments as such.

Contributions are accepted under the Apache License 2.0, as in [LICENSE](LICENSE).
