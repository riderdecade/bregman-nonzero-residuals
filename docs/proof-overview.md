# Proof overview

This note describes the mathematical argument and shows where each step lives in
the library. Notation is that of [problem.md](problem.md): $`t_{k+1}`$ carries the
subgradient certificate, $`x_{k+1}`$ (resp. $`z_{k+1}`$) is the reported kernel point,
$`\Delta_k`$ is the inclusion residual, $`D=D_\varphi`$, $`F=P+f`$ and
$`F_{\ast}=\inf_QF`$. File names below refer to `BregmanResidual/FullRelative*.lean`; the
prefix `FullRelative` is dropped.

## 1. The idea

In the source analysis the zero residual removes the error term
$`\langle\Delta_k,t_{k+1}-w\rangle`$ from the basic inequality. If $`\Delta_k\ne0`$
this term survives, and it cannot be bounded uniformly in the comparator $`w`$.
The tests (R1) and (R2) charge it against the left-hand side with a factor
$`\lVert t_{k+1}\rVert+R_k`$, where $`R_k\to\infty`$. For a *fixed* comparator $`w`$ the factor
dominates $`\lVert t_{k+1}-w\rVert`$ from some index $`m(w)`$ on, so from there on the source
inequality holds. Because the convergence statements are limits, and the
comparators $`w`$ can be chosen with $`F(w)`$ arbitrarily close to $`F_{\ast}`$, a finite
prefix per comparator is harmless.

## 2. One step (Algorithm 1)

For $`w\in S=\mathrm{dom}\,P\cap\mathrm{dom}\,\varphi`$ with $`\lVert w\rVert\le R_k`$:

* the $`\delta_k`$-subgradient inequality at $`t_{k+1}`$ bounds $`P(t_{k+1})-P(w)`$;
* relative smoothness (from $`x_k`$ to $`t_{k+1}`$) and convexity of $`f`$ at $`x_k`$
  bound $`f(t_{k+1})-f(w)`$;
* the Bregman four-point identity rewrites
  $`\langle\nabla\varphi(x_{k+1})-\nabla\varphi(x_k),t_{k+1}-w\rangle`$;
* (R1) and Cauchy-Schwarz absorb the residual term, $`\delta_k`$ and
  $`D(t_{k+1},x_{k+1})`$.

The result, with $`c=\lambda-L-\lambda\sigma>0`$, is

```math
F(t_{k+1})-F(w)+c\,D(t_{k+1},x_k)\le\lambda\bigl[D(w,x_k)-D(w,x_{k+1})\bigr].
```

| Step | Declarations | File |
| --- | --- | --- |
| four-point identity, residual absorbed on a ball | `bregman_four_point`, `residual_inner_le` | `Geometry` |
| one-step inequality | `twoPoint_descent` | `Basic` |
| subgradient and smoothness at the actual points | `delta_subgradient_comparator`, `restricted_smoothness_at_step` | `AssumptionABridge` |
| supporting inequality from convexity and derivative | `convex_support_of_hasFDerivAt` | `ConvexSupport` |

## 3. Summation and the three alternatives (Algorithm 1)

Sum the one-step inequality over a tail $`k\ge m`$ (`twoPoint_tail_telescope`,
`twoPoint_tail_comparator_bound` in `Telescoping`). All summands are
nonnegative, so after dividing by $`n`$ the Cesaro means of the objective gap and
of $`D(t_{k+1},x_k)`$ are at most $`\lambda D(w,x_m)/n+e(w)`$ with
$`e(w)=F(w)-F_{\ast}`$. Letting $`n\to\infty`$ and then $`F(w)\downarrow F_{\ast}`$ gives vanishing
Cesaro means (`finite_average_vanishes_of_eventual_tail` in `Cesaro`). By
convexity this gives convergence at the averaged output (`Averaged`).

The last iterate needs one of three extra conditions.

1. **An attained optimum $`w_{\ast}`$.** Take $`w=w_{\ast}`$ so that $`e(w_{\ast})=0`$. The gaps and
   $`D(t_{k+1},x_k)`$ are summable (`OptimumValues`, `TailSummable`), giving
   last-iterate convergence and the averaged rate $`O(1/n)`$ (`AverageRate`).
2. **$`\sigma\le(\lambda-L)/(2\lambda)`$.** Use $`w=t_k`$, admissible because
   $`R_k\ge\lVert t_k\rVert`$. Then $`A_k=F(t_k)-F_{\ast}+\lambda D(t_k,x_k)`$ is nonincreasing
   (`algorithm1_energy_step_of_descent` in `LastIterate`), and a nonincreasing
   nonnegative sequence with vanishing Cesaro mean tends to zero
   (`antitone_nonneg_of_average_zero`). With an attained optimum $`A_k`$ is
   summable, hence $`o(1/n)`$ (`SmallSigmaRate`, `SmallSigmaSource`).
3. **A weighted condition**
   $`\frac1{n+1}\sum_{k\le n}kD(t_{k+1},x_{k+1})\to0`$. For a general $`\sigma`$,
   $`A_k`$ is quasi-monotone, $`A_{k+1}\le A_k+qD(t_{k+1},x_{k+1})`$, and a triangular
   summation bounds $`F(t_n)-F(w)`$ by a prefix term, a multiple of $`e(w)`$, and the
   weighted sum (`WeightedLast`, `WeightedRate`, `WeightedSource`).

The three alternatives are combined into one statement in `Algorithm1Resolution`
and `ERealAlgorithm1Cases`.

## 4. Convergence of the sequences (Assumption B)

Assume B1 to B4, bounded $`(t_k)`$ and an attained optimum. For every optimum $`w`$
the one-step inequality makes $`D(w,x_k)`$ eventually nonincreasing
(`Iterates`), so B2 bounds $`(x_k)`$. A convergent subsequence $`x_{k_j}\to u`$ gives
$`t_{k_j}\to u`$ by B4 (since $`D(t_{k_j},x_{k_j})\to0`$), $`u`$ is optimal by
closedness (`ClosedObjective`, `ERealCluster`), B3 gives $`D(u,x_{k_j})\to0`$, so
$`D(u,x_k)\to0`$ along the whole sequence, and B4 shows all cluster points
coincide (`BTransfer`, `SequenceConvergence`, `ERealBConvergence`,
`SourceBPackage`). With B1 an optimum attained over $`Q`$ lies in the feasible
domain (`QOptimumFeasible`, `SourceBFromQ`).

## 5. Algorithm 2

The inertial step is the same calculation with the convex combination
$`x_{k+1}=(1-\theta_k)x_k+\theta_kt_{k+1}`$, the expansion of $`f(x_{k+1})`$ around
$`y_k`$, and Assumption C bounding the remainder by $`\tau L\theta_k^\gamma D(t_{k+1},z_k)`$
(`InertialStep`). With $`a_k=\theta_k^{-\gamma}(1-\theta_k)`$,
$`E_k(w)=a_k(F(x_k)-F(w))+\lambda D(w,z_k)`$ and the momentum defect
$`h_{k+1}=\theta_k^{-\gamma}-a_{k+1}\ge0`$ (`Momentum`), the test (R2) gives, for
$`k\ge m(w)`$,

```math
E_{k+1}(w)\le E_k(w)+h_{k+1}\,e(w)
```

(`InertialEnergy`, `InertialRecurrence`). Iterating and using that the
cumulative defect is $`O((k+1)^\gamma)`$ (`MomentumGrowth`, `MomentumUniform`) yields
$`\limsup F(x_{k+1})\le F(w)+C\,e(w)`$ with $`C`$ independent of $`w`$ (`InertialTail`,
`InertialLimit`), hence $`F(x_k)\to F_{\ast}`$. At an attained optimum $`e(w_{\ast})=0`$ and the
rate $`O((k+1)^{-\gamma})`$ follows (`InertialRate`); bounded runs have only
optimal cluster points (`InertialCluster`). The invariance of the feasible set
under the updates is in `Algorithm2Invariant` (`algorithm2_source_x_feasible`), and
`SourceAlgorithm2` turns the energy recursion into objective convergence under
the source hypotheses.

## 6. Extended-real model

The source works with functions into $`(-\infty,+\infty]`$. The estimates above
are proved for real-valued representatives on the finite domains
(`ERealRepresentation`), and transported back:

* the infimum identity $`\inf_QF=\inf_{\mathrm{dom}\,P\cap\mathrm{dom}\,\varphi}F`$
  from an interior feasible point and convexity (`Domain`, `ERealRepresentation`);
* near-optimal comparators in $`S`$, and the fact that $`R_k`$ eventually exceeds
  $`\lVert w\rVert`$ (`Domain`, `SourceAlgorithm1`);
* attained optima are transported between the two models (`ERealOptimum`);
* the statements about objective values, rates and clusters are re-proved with
  the extended-real objective and $`F_{\ast}=\inf_Q(P+f)`$ (`ERealAlgorithm1*`,
  `ERealAlgorithm2*`, `ERealSmallSigmaRate`, `ERealCluster`).

## 7. Nonzero residuals exist

Suppose $`p\in X\cap\mathrm{int}\,\mathrm{dom}\,\varphi`$ minimizes the exact subproblem and
$`p\ne a`$ for the base point $`a`$ (`ExactSubproblem` shows that an interior
minimizer yields an exact subgradient $`g_s\in\partial_0P(p)`$ with zero residual).
Take $`t=p`$, $`\delta=0`$ and $`b_\eta=(1-\eta)p+\eta a`$ for $`0<\eta<1`$. Then
$`b_\eta\in X\cap\mathrm{int}\,\mathrm{dom}\,\varphi`$ by convexity, and the new residual is
$`\lambda[\nabla\varphi(b_\eta)-\nabla\varphi(p)]`$ (for Algorithm 2 with
$`\lambda\theta^{\gamma-1}`$). It is nonzero because strict convexity makes
$`\nabla\varphi`$ injective on the interior (`strict_kernel_grad_injective_at_pair`).
Continuity of $`\nabla\varphi`$ on the interior (`GradientContinuity`) gives
$`\Delta\to0`$ and $`D(p,b_\eta)\to0`$ as $`\eta\downarrow0`$, while the right-hand
side tends to $`\sigma D(p,a)>0`$. So (R1), resp. (R2), holds for all small
$`\eta`$ (`NonzeroCertificate`, `NonzeroFeasible`, `NonzeroSource`,
`ERealNonzeroFeasible`, `ERealExactFeasible`, `ERealA5Step`). If $`p=a`$ the exact
candidate with residual zero is accepted.

A concrete rational instance with a nonzero residual ($`\varphi=P=u^2/2`$,
$`f=0`$, $`\lambda=1`$, $`\sigma=1/4`$, initial points $`1`$, accepted pair $`t=1/2`$,
$`b=51/100`$, residual $`1/100`$) is verified in `Certificate`.

Global uniqueness of the exact minimizer (including boundary-domain
competitors) follows from strict convexity of $`\varphi`$ on the interior once
an interior minimizer exists: a second minimizer would give a midpoint
strictly better than the minimum (`A5Unique`, `A5GlobalUnique`,
`A5InertialUnique`, `ERealA5Global`).

## 8. Zero-residual retention and the σ = 0 inertial rule

If $`\Delta=0`$ the new tests reduce to the source tests, so every certificate
accepted by the source rule is accepted (`ZeroRetention`). For Algorithm 2 with
$`\sigma=0`$ the source rule has $`\Delta_k=0`$ and the residual penalty in (R2)
vanishes; the same energy argument applies (`SourceAlgorithm2Zero`).

## 9. Assembly

`SourceA1` packages A1; `SourceA1A5Package` packages A1 to A4 as
`SourceProblemA1A4` and proves the Algorithm 1 main theorem from the pieces above;
`SourceAlgorithm2Package` does the same for Algorithm 2 under Assumption C.
`Results.lean` restates the headline statements.
