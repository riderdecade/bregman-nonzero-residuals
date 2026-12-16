# The problem and the formal statement

## Source

Lei Yang and Kim-Chuan Toh, *Inexact Bregman Proximal Gradient Method and its
Inertial Variant with Absolute and Partial Relative Stopping Criteria*,
[arXiv:2109.05690](https://arxiv.org/abs/2109.05690) (version 5 used here);
Mathematics of Operations Research, DOI
[10.1287/moor.2023.0328](https://doi.org/10.1287/moor.2023.0328) (the publisher
site answers automated requests with HTTP 403, so the link was not checked).

At the end of the discussion of Algorithm 1 (Section 3, [page 9 of version
5](https://arxiv.org/pdf/2109.05690v5#page=9)) the authors write that, in the
convergence analysis of their *partial* relative stopping criterion, the
inclusion error term $`\Delta_k`$ has to vanish, and continue:

> Thus, it would be interesting to explore whether the requirement $`\Delta_k=0`$
> can be removed in our methods, which we will leave for future research.

(The catalog record transcribes the requirement as $`\lVert \Delta_k\rVert=0`$. In this
repository $`\Delta_k`$ is called the *inclusion residual*.)

The question is catalogued as `W4408928070_p0` in the
[Open Problems in Operations Research
catalog](https://github.com/AI-in-Math-OR/open-problems-in-or)
([record](https://raw.githubusercontent.com/AI-in-Math-OR/open-problems-in-or/main/data/llm_math_export/problems/W4408928070_p0.json));
the catalog flags this record's export mode as `unverified`.

Related preprints that allow nonzero error terms in relative rules for other
algorithms:

- L. Yang, J. Hu, K.-C. Toh, *An Inexact Bregman Proximal
  Difference-of-Convex Algorithm with Two Types of Relative Stopping
  Criteria*, [arXiv:2406.04646](https://arxiv.org/abs/2406.04646). Its relative
  rules (SC1), (SC2) accept a nonzero error term in a method that contains an
  inexact Bregman proximal gradient method as a special case; its criteria are
  evaluated at a single point, not at the two points used here.
- Z. Fan, L. Tang, X. Yang, *An Inexact Proximal Gradient Method for Composite
  Multiobjective Optimization with Absolute and Relative Stopping Criteria*,
  [arXiv:2611.22361](https://arxiv.org/abs/2611.22361), which is Euclidean.

## The setting of the source

Minimize $`F=P+f`$ over $`Q=\overline{\mathrm{dom}\,\varphi}`$ in a
finite-dimensional Euclidean space $`E`$, where

- $`\varphi`$ is a Legendre-type kernel with Bregman distance
  $`D_\varphi(u,v)=\varphi(u)-\varphi(v)-\langle\nabla\varphi(v),u-v\rangle`$,
- $`P`$ and $`f`$ are proper closed convex, $`f`$ is differentiable on
  $`\mathrm{int}\,\mathrm{dom}\,\varphi`$ and $`L`$-smooth relative to
  $`\varphi`$ on a closed convex set $`X`$ (Definition 2.1 of the source).

The source's Assumption A has five parts, A1 to A5, listed in the table below.
Assumption B (B1 to B4) concerns the kernel and is used for convergence of the
sequences. Assumption C is a stronger smoothness condition for the inertial
method, together with a momentum schedule $`(\theta_k)`$.

### Algorithm 1 (inexact Bregman proximal gradient)

At step $`k`$, with base point $`x_k\in X\cap\mathrm{int}\,\mathrm{dom}\,\varphi`$,
find two points $`x_{k+1}\in X\cap\mathrm{int}\,\mathrm{dom}\,\varphi`$ and
$`t_{k+1}\in\mathrm{dom}\,P\cap\mathrm{dom}\,\varphi`$ and a
$`\delta_k`$-subgradient $`g_k\in\partial_{\delta_k}P(t_{k+1})`$ such that the
*residual*

```math
\Delta_k=g_k+\nabla f(x_k)+\lambda\bigl(\nabla\varphi(x_{k+1})-\nabla\varphi(x_k)\bigr)
```

satisfies a stopping test. The subgradient certificate sits at $`t_{k+1}`$ and the
kernel gradient at $`x_{k+1}`$; these two points are kept distinct, which is
what "two-point" means. (The source writes $`\tilde x_{k+1}`$ for $`t_{k+1}`$.)

The source's partial relative test (ReSC) is

```math
\Delta_k=0\quad\text{and}\quad\frac{\delta_k}{\lambda}+D_\varphi(t_{k+1},x_{k+1})\le\sigma\,D_\varphi(t_{k+1},x_k),
```

with $`\lambda>L`$ and $`0\le\sigma<1-L/\lambda`$.

### Algorithm 2 (inertial variant)

With $`y_k=(1-\theta_k)x_k+\theta_kz_k`$ the base point of the smooth part,
$`z_k`$ the base point of the kernel, and $`x_{k+1}=(1-\theta_k)x_k+\theta_kt_{k+1}`$,
the residual is

```math
\Delta_k=g_k+\nabla f(y_k)+\lambda\theta_k^{\gamma-1}\bigl(\nabla\varphi(z_{k+1})-\nabla\varphi(z_k)\bigr),\qquad g_k\in\partial_{\delta_k}P(t_{k+1}),
```

and the source test (ReSC') is $`\Delta_k=0`$ and
$`D_\varphi(t_{k+1},z_{k+1})+\theta_k^{1-\gamma}\delta_k/\lambda\le\sigma D_\varphi(t_{k+1},z_k)`$.

## The tests studied here

The two tests that allow $`\Delta_k\ne0`$ are

**Algorithm 1 (R1)** uses $`R_k=\max\{k+1,\lVert t_k\rVert\}`$.

```math
\frac{\delta_k}{\lambda}+D_\varphi(t_{k+1},x_{k+1})+\frac{(\lVert t_{k+1}\rVert+R_k)\,\lVert \Delta_k\rVert}{\lambda}\le\sigma D_\varphi(t_{k+1},x_k)
```

**Algorithm 2 (R2)**

```math
D_\varphi(t_{k+1},z_{k+1})+\frac{\theta_k^{1-\gamma}}{\lambda}\Bigl[\delta_k+(\lVert t_{k+1}\rVert+k+1)\lVert \Delta_k\rVert\Bigr]\le\sigma D_\varphi(t_{k+1},z_k)
```

Everything on the left is computable from the quantities an inner solver
produces. The factor $`\lVert t_{k+1}\rVert+R_k`$ bounds $`\lVert t_{k+1}-w\rVert`$ for every
comparator $`w`$ with $`\lVert w\rVert\le R_k`$; since $`R_k\to\infty`$, each fixed comparator
is eventually covered. Two consequences follow directly from the shape of the tests.

- **Zero residual recovers the source.** If $`\Delta_k=0`$, (R1) and (R2) are
  exactly (ReSC) and (ReSC'). Hence a certificate accepted by the source rule is
  accepted by the new rule.
- **$`\sigma>0`$ is needed for a nonzero residual.** Every term on the left is
  nonnegative and $`k+1>0`$, so $`\sigma=0`$ forces $`\Delta_k=0`$.

## What the formal statements say

All statements live in the namespace `FullRelative` and are restated with their
full types in [`BregmanResidual/Results.lean`](../BregmanResidual/Results.lean)
(namespace `BregmanResidual`). The formal model follows the source with the
following dictionary.

| Source object | Formal object | File |
| --- | --- | --- |
| $`P,f,\varphi:E\to(-\infty,+\infty]`$ | `P f phi : E → EReal`, with `eRealFiniteDomain u = {x \| u x ≠ ⊤}` and finite representative `eRealFiniteValue u x = (u x).toReal` | `FullRelativeERealRepresentation.lean` |
| proper, closed, convex | `∀ x, u x ≠ ⊥`, `LowerSemicontinuous u`, `ERealEpigraphConvex u` | `FullRelativeERealRepresentation.lean` |
| $`D_\varphi(u,v)`$ | `bregman φ ∇φ u v` | `FullRelativeGeometry.lean` |
| $`g\in\partial_\delta P(t)`$ | `IsDeltaSubgradientOn (eRealFiniteDomain P) (eRealFiniteValue P) g δ t` | `FullRelativeAssumptionABridge.lean` |
| A1: essentially smooth, strictly convex on the interior, $`\overline{\mathrm{dom}\,\varphi}=Q`$ | `SourceLegendreA1` (with `SourceEssentiallySmooth`) | `FullRelativeSourceA1.lean` |
| A2, A3, A4 (with $`X`$, $`L`$) | `SourceProblemA1A4 P f phi gradf gradphi Q X L` | `FullRelativeSourceA1A5Package.lean` |
| A5 for Algorithm 1 along the given run | `SourceAlgorithm1A5AlongRun` | `FullRelativeSourceA1A5Package.lean` |
| A5 for Algorithm 2 along the given run | `SourceAlgorithm2A5AlongRun` | `FullRelativeSourceAlgorithm2Package.lean` |
| Assumption C | `RestrictedInertialSmoothnessOn` | `FullRelativeInertialStep.lean` |
| momentum conditions (4.2a), (4.2b) | hypotheses `hupper` and `hdefect : 0 ≤ momentumDefect θ γ k` | `FullRelativeMomentum.lean` |
| B3, B4 | `SourceB3`, `SourceB4` (B1, B2 are written out in the theorem) | `FullRelativeBTransfer.lean` |
| the tests (R1), (R2) | hypothesis `hstop` of the theorems | `FullRelativeSourceA1A5Package.lean`, `FullRelativeSourceAlgorithm2Package.lean` |

Two points of this formalization deserve attention when reading the statements.

1. **A5 is a hypothesis along the run.** For every $`k`$ the exact subproblem at
   the actual base point has a unique minimizer in $`\mathrm{int}\,\mathrm{dom}\,\varphi`$. Existence is
   assumed (as in the source). Uniqueness among *all* feasible points,
   including boundary points of $`\mathrm{dom}\,\varphi`$, then follows from A1
   (`eReal_a5_algorithm1_global_unique`, `eReal_a5_algorithm2_global_unique`).
2. **Candidate availability is a statement about existence.** The second
   conjunct of the two main theorems says that at every step there is a pair
   $`(p,b)`$, a certificate $`g_s\in\partial_0P(p)`$ and a residual
   $`g_s+\nabla f(x_k)+\lambda(\nabla\varphi(b)-\nabla\varphi(x_k))`$ passing the test,
   and that this residual is nonzero whenever the exact minimizer $`p`$ differs
   from the base point. The construction takes $`b`$ on the segment from $`p`$
   towards the base point. It does not say that a particular inner solver
   produces such a pair, and it makes no statement about the work needed.

The headline theorems are:

| Statement | Theorem in `Results.lean` |
| --- | --- |
| Algorithm 1: objective values at $`t_k`$ converge to $`\inf_QF`$ when an optimum is attained, or $`\sigma\le(\lambda-L)/(2\lambda)`$, or $`\frac1{n+1}\sum_{k\le n}kD_\varphi(t_{k+1},x_{k+1})\to0`$; nonzero candidates exist | `main_algorithm1_convergence_and_nonzero_steps` |
| Algorithm 2: objective values at $`x_k`$ converge to $`\inf_QF`$; nonzero candidates exist | `main_algorithm2_convergence_and_nonzero_steps` |
| Algorithm 1: with B1 to B4, bounded $`(t_k)`$ and an attained optimum, $`x_k`$ and $`t_k`$ converge to one optimal point | `main_algorithm1_two_sequences_converge` |
| Algorithm 2 with the literal source rule ($`\sigma=0`$, $`\Delta_k=0`$) converges in the extended-real model | `main_algorithm2_zero_relative_convergence` |
| a zero-residual certificate accepted by the source rule is accepted by (R1), resp. (R2) | `main_algorithm1_zero_residual_retained`, `main_algorithm2_zero_residual_retained` |
| Algorithm 1: attained averaged rate $`O(1/n)`$ | `main_algorithm1_averaged_attained_rate` |
| Algorithm 2: attained rate $`O((k+1)^{-\gamma})`$ | `main_algorithm2_attained_rate` |

Further statements (last-iterate rates, optimal cluster points, A5 uniqueness)
are listed in the README.

## How the formal statements differ from the source

- **The test is modified.** (R1) and (R2) add a residual penalty with a
  growing radius to the source tests. The theorems show that the modified tests
  retain the source conclusions; they do not show that the source tests with
  an arbitrary nonzero $`\Delta_k`$ and no further penalty work.
- **Algorithm 1 is treated for $`\sigma>0`$ only.** The source also allows
  $`\sigma=0`$ (exact subproblem solutions). With $`\sigma=0`$ the new test forces
  $`\Delta_k=0`$, and Algorithm 1 is not formalized in that case. For Algorithm 2
  the case $`\sigma=0`$, $`\Delta_k=0`$ is covered by
  `sourceA1A5C_algorithm2_zero_relative_convergence`.
- **Convergence is for the objective values at $`t_k`$ (Algorithm 1) and $`x_k`$
  (Algorithm 2)**, as in the source. The two sequences of Algorithm 1 converge
  only under B1 to B4.
- **Hypotheses were not compared line by line.** The formal hypotheses
  (A1 to A5, B1 to B4, C, the momentum schedule, parameter ranges) were
  transcribed from the source and read against version 5 in places, but they
  have not been checked against the source text systematically. Small
  deviations in a hypothesis would change what the theorems say.
- **No inner solver, no complexity.** Nothing is claimed about how to find
  certificates passing (R1) or (R2), or about their cost.
- **Finite-dimensionality** of $`E`$ is assumed in the packages that need
  continuity of gradients, as in the source setting.
