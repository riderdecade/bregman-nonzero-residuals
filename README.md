# Nonzero residuals in two-point inexact Bregman proximal gradient methods

**Problem `W4408928070_p0`** of the Open Problems in Operations Research catalog ·
asked by Lei Yang and Kim-Chuan Toh · formalized in lean 4 with Mathlib

[中文说明](README.zh-CN.md)

| Link | Where it goes |
| --- | --- |
| **Source paper** | L. Yang, K.-C. Toh, *Inexact Bregman Proximal Gradient Method and its Inertial Variant with Absolute and Partial Relative Stopping Criteria*, [arXiv:2109.05690](https://arxiv.org/abs/2109.05690) |
| **The question (Section 3, version 5, page 9)** | [arxiv.org/pdf/2109.05690v5#page=9](https://arxiv.org/pdf/2109.05690v5#page=9) |
| Journal version | *Mathematics of Operations Research*, [doi:10.1287/moor.2023.0328](https://doi.org/10.1287/moor.2023.0328) (the publisher site blocks automated access with HTTP 403; not checked) |
| Catalog entry | `W4408928070_p0` in [AI-in-Math-OR/open-problems-in-or](https://github.com/AI-in-Math-OR/open-problems-in-or) ([JSON record](https://raw.githubusercontent.com/AI-in-Math-OR/open-problems-in-or/main/data/llm_math_export/problems/W4408928070_p0.json)) |
| Related work | [arXiv:2406.04646](https://arxiv.org/abs/2406.04646) (Yang, Hu, Toh: an inexact Bregman proximal difference-of-convex algorithm with two types of relative stopping criteria) · [arXiv:2611.22361](https://arxiv.org/abs/2611.22361) (Fan, Tang, Yang: an inexact proximal gradient method for composite multiobjective optimization with absolute and relative stopping criteria) |
| Paper in this repository | [paper/paper.pdf](paper/paper.pdf) |

> **The question.** In the analysis of their *partial* relative stopping criterion the
> authors require the inclusion error term $`\Delta_k`$ to be zero, and write: *"it would be
> interesting to explore whether the requirement $`\Delta_k=0`$ can be removed in our
> methods, which we will leave for future research."*
> — Yang and Toh, Section 3, version 5, page 9 (the catalog record transcribes the
> requirement as $`\lVert\Delta_k\rVert=0`$)

| | Answer proved here | lean theorem |
| --- | --- | --- |
| Can a nonzero residual be allowed in the relative test of Algorithm 1 (inexact Bregman proximal gradient) and still give objective convergence? | **Yes, for a modified test (R1) with a residual penalty, and for $`\sigma>0`$** | [`main_algorithm1_convergence_and_nonzero_steps`](BregmanResidual/Results.lean) |
| The same for Algorithm 2 (inertial variant)? | **Yes, for a modified test (R2), $`\sigma>0`$** | [`main_algorithm2_convergence_and_nonzero_steps`](BregmanResidual/Results.lean) |
| Do the two sequences of Algorithm 1 still converge? | **Yes under B1 to B4, bounded $`t_k`$, attained optimum** | [`main_algorithm1_two_sequences_converge`](BregmanResidual/Results.lean) |
| Are nonzero-residual certificates ever accepted? | **Yes, at every step whose exact subproblem minimizer differs from the base point** | second conjunct of the first two theorems |

> [!IMPORTANT]
> **What is checked, and what is not.**
>
> - **Checked by computer:** the theorems are proved for the definitions and
>   hypotheses written in the library. lean verifies this mechanically, and
>   the theorems use only the three standard axioms.
> - **Not checked by anyone yet:** that the formal hypotheses coincide with the
>   assumptions of Yang and Toh. The assumptions (A1 to A5, B1 to B4, C, the momentum
>   schedule, the parameter ranges) were **not compared against the source
>   text line by line**, and no human expert has reviewed the formal statements.
> - **The test is modified.** The tests (R1) and (R2) add a residual penalty with a
>   growing radius to the source tests. With zero residual they are exactly the
>   source tests. The theorems do not say that the source test with an arbitrary
>   nonzero residual and no penalty works.
> - **Algorithm 1 is handled only for $`\sigma>0`$.** (For $`\sigma=0`$ the new test
>   forces a zero residual.) The literal $`\sigma=0`$, zero-residual rule is
>   formalized for Algorithm 2 only.
> - **Candidates are existence statements.** Accepted nonzero-residual
>   certificates are shown to *exist*; nothing is said about how an inner solver
>   finds them or what that costs.
> - **No claim to be first.** A priority check against the literature has not been
>   done; related work with nonzero error terms exists (see above).

## The problem

### In words

Minimize $`F=P+f`$ over $`Q=\overline{\operatorname{dom}\varphi}`$ where $`P,f`$ are proper closed convex,
$`f`$ is smooth relative to a Legendre kernel $`\varphi`$, and the Bregman proximal
gradient step $`\min_x P(x)+\langle\nabla f(x_k),x-x_k\rangle+\lambda D_\varphi(x,x_k)`$ is only solved
inexactly. Yang and Toh's inexact methods certify an approximate solution with
*two* points: a point $`t_{k+1}`$ carrying a $`\delta_k`$-subgradient of $`P`$, and a
reported kernel point $`x_{k+1}`$. The *residual*

$$\Delta_k=g_k+\nabla f(x_k)+\lambda\bigl(\nabla\varphi(x_{k+1})-\nabla\varphi(x_k)\bigr),\quad g_k\in\partial_{\delta_k}P(t_{k+1}),$$

measures how far the inclusion is from holding exactly. The source's partial
relative rule demands $`\Delta_k=0`$. The question is whether a rule that
tolerates $`\Delta_k\ne0`$ keeps the convergence results.

### Precisely

| Object | Definition |
| --- | --- |
| Source rule (ReSC) | $`\Delta_k=0`$ and $`\delta_k/\lambda+D_\varphi(t_{k+1},x_{k+1})\le\sigma D_\varphi(t_{k+1},x_k)`$ |
| Test studied here, Algorithm 1 (R1) | $`\delta_k/\lambda+D_\varphi(t_{k+1},x_{k+1})+(\lVert t_{k+1}\rVert+R_k)\lVert\Delta_k\rVert/\lambda\le\sigma D_\varphi(t_{k+1},x_k)`$, with $`R_k=\max\{k+1,\lVert t_k\rVert\}`$ |
| Test studied here, Algorithm 2 (R2) | $`D_\varphi(t_{k+1},z_{k+1})+\theta_k^{1-\gamma}[\delta_k+(\lVert t_{k+1}\rVert+k+1)\lVert\Delta_k\rVert]/\lambda\le\sigma D_\varphi(t_{k+1},z_k)`$ |
| Parameters | Algorithm 1: $`\lambda>L`$, $`0<\sigma<(\lambda-L)/\lambda`$. Algorithm 2: $`\lambda>0`$, $`\sigma>0`$ with $`\lambda-\tau L-\lambda\sigma\ge0`$ (and $`\sigma=0`$ with $`\Delta_k=0`$ separately) |

Full definitions and the dictionary to the formal objects: [docs/problem.md](docs/problem.md).

## Verify it yourself

You need [elan](https://github.com/leanprover/elan) (it installs the pinned lean
version automatically), `git`, `bash`, and several GB of free disk space.

```sh
git clone https://github.com/riderdecade/bregman-nonzero-residuals.git bregman-nonzero-residuals
cd bregman-nonzero-residuals
scripts/verify.sh
```

The script downloads prebuilt Mathlib, then

1. checks that the sources contain no `sorry`, new axiom or `native_decide`;
2. builds every module;
3. checks that the headline and internal theorems exist and use only the
   standard axioms `propext`, `Classical.choice` and `Quot.sound`;
4. replays the proofs in the lean kernel, starting from an empty environment.

It ends with `verification PASSED`. Without `bash`, run steps 2 to 4 directly:

```sh
lake exe cache get
lake build
lake env lean scripts/CheckTheorems.lean
lake env lean scripts/KernelReplay.lean
```

## What you need to read to trust the result

lean checks the proofs. What it cannot check is that the statements say what
you think they say. The statements are in
[`Results.lean`](BregmanResidual/Results.lean); the definitions they use are in:

| File | Contents |
| --- | --- |
| [`FullRelativeSourceA1.lean`](BregmanResidual/FullRelativeSourceA1.lean) | A1 (`SourceLegendreA1`) |
| [`FullRelativeSourceA1A5Package.lean`](BregmanResidual/FullRelativeSourceA1A5Package.lean) | A2 to A4 (`SourceProblemA1A4`), along-run A5 for Algorithm 1 |
| [`FullRelativeSourceAlgorithm2Package.lean`](BregmanResidual/FullRelativeSourceAlgorithm2Package.lean) | along-run A5 for Algorithm 2 |
| [`FullRelativeInertialStep.lean`](BregmanResidual/FullRelativeInertialStep.lean) | Assumption C (`RestrictedInertialSmoothnessOn`) |
| [`FullRelativeAssumptionABridge.lean`](BregmanResidual/FullRelativeAssumptionABridge.lean) | $`\delta`$-subgradients, restricted relative smoothness (Definition 2.1) |
| [`FullRelativeBTransfer.lean`](BregmanResidual/FullRelativeBTransfer.lean) | B3 and B4 |
| [`FullRelativeGeometry.lean`](BregmanResidual/FullRelativeGeometry.lean) | the Bregman distance |

The hypotheses are discussed in [docs/problem.md](docs/problem.md).

## All main theorems

Headline theorems (namespace `BregmanResidual`, file
[`Results.lean`](BregmanResidual/Results.lean)):

| Theorem | What it says |
| --- | --- |
| `main_algorithm1_convergence_and_nonzero_steps` | Algorithm 1, test (R1): objective convergence under the three source alternatives; per-step nonzero candidates |
| `main_algorithm2_convergence_and_nonzero_steps` | Algorithm 2, test (R2): objective convergence; per-step nonzero candidates |
| `main_algorithm1_two_sequences_converge` | Algorithm 1: $`x_k`$ and $`t_k`$ converge to one optimum under B1 to B4 |
| `main_algorithm2_zero_relative_convergence` | Algorithm 2, source rule with $`\sigma=0`$ and $`\Delta_k=0`$ |
| `main_algorithm1_zero_residual_retained` | a certificate accepted by the source rule passes (R1) |
| `main_algorithm2_zero_residual_retained` | a certificate accepted by the source rule passes (R2) |
| `main_algorithm1_averaged_attained_rate` | Algorithm 1: $`O(1/n)`$ averaged rate with an attained optimum |
| `main_algorithm2_attained_rate` | Algorithm 2: $`O((k+1)^{-\gamma})`$ rate with an attained optimum |

Underlying theorems (namespace `FullRelative`):

| Theorem | What it says | File |
| --- | --- | --- |
| `sourceA1A5_algorithm1_convergence_and_nonzero_steps` | Algorithm 1 main package | [SourceA1A5Package](BregmanResidual/FullRelativeSourceA1A5Package.lean) |
| `algorithm1_eReal_last_objective_by_cases` | last-iterate objective convergence, three alternatives | [ERealAlgorithm1Cases](BregmanResidual/FullRelativeERealAlgorithm1Cases.lean) |
| `algorithm1_eReal_averaged_attained_rate` | attained averaged $`O(1/n)`$ | [ERealAlgorithm1AverageRate](BregmanResidual/FullRelativeERealAlgorithm1AverageRate.lean) |
| `algorithm1_eReal_attained_weighted_rate` | attained last-value $`O(1/n)`$ under the weighted condition | [ERealAlgorithm1Rate](BregmanResidual/FullRelativeERealAlgorithm1Rate.lean) |
| `algorithm1_eReal_small_sigma_objective_tendsto` | last-value convergence for small $`\sigma`$ | [ERealAlgorithm1](BregmanResidual/FullRelativeERealAlgorithm1.lean) |
| `algorithm1_eReal_small_sigma_little_o` | attained last-value $`o(1/n)`$ for small $`\sigma`$ | [ERealSmallSigmaRate](BregmanResidual/FullRelativeERealSmallSigmaRate.lean) |
| `algorithm1_eReal_two_sequences_converge_of_B` | two sequences converge under B1 to B4 | [ERealBConvergence](BregmanResidual/FullRelativeERealBConvergence.lean) |
| `sourceA1A5B_algorithm1_two_sequences_converge` | the same in the packaged model | [SourceBPackage](BregmanResidual/FullRelativeSourceBPackage.lean) |
| `sourceA1A5B_algorithm1_two_sequences_converge_of_Q_optimum` | the same, with the optimum quantified over $`Q`$ | [SourceBFromQ](BregmanResidual/FullRelativeSourceBFromQ.lean) |
| `sourceA1A5C_algorithm2_convergence_and_nonzero_steps` | Algorithm 2 main package | [SourceAlgorithm2Package](BregmanResidual/FullRelativeSourceAlgorithm2Package.lean) |
| `sourceA1A5C_algorithm2_zero_relative_convergence` | Algorithm 2, $`\sigma=0`$, $`\Delta_k=0`$ | [SourceAlgorithm2Zero](BregmanResidual/FullRelativeSourceAlgorithm2Zero.lean) |
| `algorithm2_eReal_objective_tendsto` | Algorithm 2 objective convergence | [ERealAlgorithm2](BregmanResidual/FullRelativeERealAlgorithm2.lean) |
| `algorithm2_eReal_attained_rate` | Algorithm 2 attained rate | [ERealAlgorithm2Rate](BregmanResidual/FullRelativeERealAlgorithm2Rate.lean) |
| `algorithm2_eReal_optimal_cluster` | cluster points of $`x_k`$ are optimal | [ERealAlgorithm2Cluster](BregmanResidual/FullRelativeERealAlgorithm2Cluster.lean) |
| `eReal_a5_global_minimizer_unique`, `eReal_a5_algorithm1_global_unique`, `eReal_a5_algorithm2_global_unique` | an interior A5 minimizer is the only minimizer, boundary points included | [ERealA5Global](BregmanResidual/FullRelativeERealA5Global.lean) |
| `eReal_algorithm1_step_of_A5` | at each A5 step a nonzero candidate exists | [ERealA5Step](BregmanResidual/FullRelativeERealA5Step.lean) |
| `eReal_source_nonzero_candidate_algorithm1`, `eReal_source_nonzero_candidate_algorithm2` | interpolation construction of nonzero candidates | [ERealNonzeroFeasible](BregmanResidual/FullRelativeERealNonzeroFeasible.lean) |
| `algorithm1_old_relative_accepted`, `algorithm2_old_relative_accepted` | zero-residual retention | [ZeroRetention](BregmanResidual/FullRelativeZeroRetention.lean) |

How the proofs work: [docs/proof-overview.md](docs/proof-overview.md). The paper:
[paper/paper.pdf](paper/paper.pdf).

## Relation to the source problem

| | Yang and Toh, Section 3 | This repository |
| --- | --- | --- |
| Setting | finite-dimensional Euclidean space, kernel $`\varphi`$ with A1, $`P,f`$ proper closed convex, A2 to A5, restricted relative smoothness on $`X`$ | the same, written in extended-real form (`EReal`) with A5 required along the run |
| Algorithms | iBPGM (Algorithm 1), inertial variant (Algorithm 2), absolute and partial relative tests | Algorithm 1 and Algorithm 2 with the relative tests (R1), (R2) |
| Residual | zero in the relative test | allowed to be nonzero, charged against the left side with a growing radius |
| Conclusions | objective convergence, rates, sequence convergence (Theorems 3.2, 3.3, 4.2) | the same conclusions for (R1), (R2) under the same hypotheses; Algorithm 1 for $`\sigma>0`$ only |

## What is not established

- That the formal hypotheses agree with the source text (no line-by-line comparison).
- Expert review of the definitions and proofs.
- Algorithm 1 with $`\sigma=0`$.
- That the source test with a nonzero residual and no penalty converges.
- Any statement about inner solvers, computational cost, or practical efficiency.
  The growing radius tightens the permitted residual as the iteration count
  grows, so practical efficiency is solver-dependent.
- Priority over earlier or concurrent literature.
- The journal version was not accessed; the arXiv version 5 was used.

## Repository layout

```text
BregmanResidual/
  Results.lean              the eight headline theorems
  FullRelativeGeometry, Basic, Telescoping, Cesaro      Bregman identities, one step, tail sums
  FullRelativeAssumptionABridge, ConvexSupport, Domain  source assumptions on finite domains
  FullRelativeAveraged, LastIterate, Weighted*, SmallSigma*, AverageRate   Algorithm 1 objective and rates
  FullRelativeIterates, BTransfer, SequenceConvergence, ClosedObjective    Algorithm 1 sequences under B
  FullRelativeMomentum*, Inertial*, SourceAlgorithm2    Algorithm 2
  FullRelativeExactSubproblem, GradientContinuity, Nonzero*, A5*   exact candidates, nonzero residuals
  FullRelativeEReal*        extended-real model
  FullRelativeSource*       packaged theorems
  FullRelativeCertificate, ZeroRetention   an exact rational witness, zero-residual retention
paper/                      the manuscript
docs/                       problem statement and proof overview
scripts/                    verification
```

## References

- L. Yang, K.-C. Toh, *Inexact Bregman proximal gradient method and its inertial
  variant with absolute and partial relative stopping criteria*, Mathematics of
  Operations Research, doi:[10.1287/moor.2023.0328](https://doi.org/10.1287/moor.2023.0328);
  arXiv:[2109.05690](https://arxiv.org/abs/2109.05690).
- L. Yang, J. Hu, K.-C. Toh, *An inexact Bregman proximal difference-of-convex
  algorithm with two types of relative stopping criteria*,
  arXiv:[2406.04646](https://arxiv.org/abs/2406.04646).
- Z. Fan, L. Tang, X. Yang, *An inexact proximal gradient method for composite
  multiobjective optimization with absolute and relative stopping criteria*,
  arXiv:[2611.22361](https://arxiv.org/abs/2611.22361).
- Open Problems in Operations Research catalog, entry `W4408928070_p0`,
  <https://github.com/AI-in-Math-OR/open-problems-in-or>.

## About

This formalization was developed with AI assistance. Corrections and reviews are
welcome; see [CONTRIBUTING.md](CONTRIBUTING.md). Citation metadata:
[CITATION.cff](CITATION.cff). Code: [Apache 2.0](LICENSE).

The paper in [`paper/paper.pdf`](paper/paper.pdf) is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
