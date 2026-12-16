import BregmanResidual.FullRelativeSourceA1A5Package
import BregmanResidual.FullRelativeSourceAlgorithm2Package
import BregmanResidual.FullRelativeSourceAlgorithm2Zero
import BregmanResidual.FullRelativeSourceBFromQ
import BregmanResidual.FullRelativeZeroRetention
import BregmanResidual.FullRelativeERealAlgorithm1AverageRate
import BregmanResidual.FullRelativeERealAlgorithm2Rate

/-!
# Headline statements

Each theorem below restates, with its type written out in full, one of the main
results about two-point inexact Bregman proximal gradient methods with a
relative stopping test that tolerates a nonzero inclusion residual. The proofs
are the corresponding theorems in the namespace `FullRelative`.

Conventions. `P f phi : E → EReal` are the extended-real summands and kernel,
`eRealFiniteDomain u = {x | u x ≠ ⊤}` and `eRealFiniteValue u x = (u x).toReal`
give their finite domains and finite representatives, `bregman φ ∇φ x y` is the
Bregman distance `φ x - φ y - ⟪∇φ y, x - y⟫`, and `Q` is the closure of the
kernel domain. `SourceProblemA1A4` collects Assumptions A1--A4 (with the kernel
conditions of A1 in `SourceLegendreA1`), `SourceAlgorithm1A5AlongRun` and
`SourceAlgorithm2A5AlongRun` state A5 at the subproblems of the given run, and
`RestrictedInertialSmoothnessOn` is Assumption C. `SourceB3` and `SourceB4` are
the kernel conditions B3 and B4. `IsDeltaSubgradientOn` is membership
`g ∈ ∂_δ P (t)` over the finite domain of `P`.
-/

namespace BregmanResidual

open FullRelative

/-- Algorithm 1 under Assumptions A1--A5 (A5 along the run) and the new two-point test with σ > 0: if one of the three source alternatives holds, the objective values at the reported points t_k converge to the infimum over Q; moreover, at every step there is an accepted candidate pair, certificate and residual, and the residual is nonzero whenever the exact subproblem minimizer differs from the current base point. -/
theorem main_algorithm1_convergence_and_nonzero_steps
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P f phi : E → EReal) (gradf gradphi : E → E)
    (Q X : Set E) (x t g Delta : ℕ → E) (delta : ℕ → ℝ)
    (lam L sigma : ℝ)
    (hA : SourceProblemA1A4 P f phi gradf gradphi Q X L)
    (hlam : 0 < lam) (hsigma : 0 < sigma)
    (hsigmaBound : sigma < (lam - L) / lam)
    (hx : ∀ k, x k ∈ X ∩ interior (eRealFiniteDomain phi))
    (ht0 : t 0 ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi)
    (ht : ∀ k, t (k + 1) ∈
      eRealFiniteDomain P ∩ eRealFiniteDomain phi)
    (hcert : ∀ k, IsDeltaSubgradientOn (eRealFiniteDomain P)
      (eRealFiniteValue P) (g k) (delta k) (t (k + 1)))
    (hinclude : ∀ k, Delta k = g k + gradf (x k) +
      lam • (gradphi (x (k + 1)) - gradphi (x k)))
    (hstop : ∀ k,
      delta k / lam +
        bregman (eRealFiniteValue phi) gradphi (t (k + 1)) (x (k + 1)) +
        (‖t (k + 1)‖ + max ((k : ℝ) + 1) ‖t k‖) * ‖Delta k‖ / lam ≤
      sigma * bregman (eRealFiniteValue phi) gradphi (t (k + 1)) (x k))
    (hA5 : SourceAlgorithm1A5AlongRun P phi gradf gradphi x lam)
    (hbranch :
      (∃ w ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi,
        P w + f w = sInf ((fun v => P v + f v) '' Q)) ∨
      sigma ≤ (lam - L) / (2 * lam) ∨
      Filter.Tendsto (fun n : ℕ => Finset.sum (Finset.Ico 0 (n + 1))
        (fun k => (k : ℝ) *
          bregman (eRealFiniteValue phi) gradphi
            (t (k + 1)) (x (k + 1))) / ((n + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (0 : ℝ))) :
    Filter.Tendsto (fun k => P (t k) + f (t k)) Filter.atTop
      (nhds (sInf ((fun v => P v + f v) '' Q))) ∧
    ∀ k, ∃ (p b gs residual : E),
      p ∈ eRealFiniteDomain P ∩ interior (eRealFiniteDomain phi) ∧
      b ∈ X ∩ interior (eRealFiniteDomain phi) ∧
      IsDeltaSubgradientOn (eRealFiniteDomain P)
        (eRealFiniteValue P) gs 0 p ∧
      residual = gs + gradf (x k) +
        lam • (gradphi b - gradphi (x k)) ∧
      (0 : ℝ) / lam +
        bregman (eRealFiniteValue phi) gradphi p b +
        (‖p‖ + max ((k : ℝ) + 1) ‖t k‖) * ‖residual‖ / lam ≤
          sigma * bregman (eRealFiniteValue phi) gradphi p (x k) ∧
      (p ≠ x k → residual ≠ 0)
    :=
  FullRelative.sourceA1A5_algorithm1_convergence_and_nonzero_steps
    P f phi gradf gradphi Q X x t g Delta delta lam L sigma hA hlam hsigma hsigmaBound hx ht0 ht hcert hinclude hstop hA5 hbranch

/-- Algorithm 2 (inertial) under Assumptions A1--A5 and C, the source momentum schedule, and the new two-point test with σ > 0: the objective values at x_k converge to the infimum over Q, and at every step an accepted candidate with nonzero residual exists whenever the exact subproblem minimizer differs from the current kernel base point z_k. -/
theorem main_algorithm2_convergence_and_nonzero_steps
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P f phi : E → EReal) (gradf gradphi : E → E)
    (Q X : Set E) (x z t g Delta : ℕ → E)
    (delta theta : ℕ → ℝ)
    (gamma alpha lam L tau sigma : ℝ)
    (hA : SourceProblemA1A4 P f phi gradf gradphi Q X L)
    (hC : RestrictedInertialSmoothnessOn X
      (eRealFiniteDomain P) (eRealFiniteDomain phi)
      (eRealFiniteValue f) (eRealFiniteValue phi)
      gradf gradphi L tau gamma)
    (hx0 : x 0 ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi)
    (ht : ∀ k, t (k + 1) ∈
      eRealFiniteDomain P ∩ eRealFiniteDomain phi)
    (hz : ∀ k, z k ∈ interior (eRealFiniteDomain phi) ∩ X)
    (htheta0 : theta 0 = 1) (htheta : ∀ k, 0 < theta k)
    (htheta1 : ∀ k, theta k ≤ 1) (hgamma : 1 ≤ gamma)
    (halpha : gamma + 1 ≤ alpha)
    (hupper : ∀ k, 1 ≤ k →
      theta k ≤ (alpha - 1) / ((k : ℝ) + alpha - 1))
    (hdefect : ∀ k, 0 ≤ momentumDefect theta gamma k)
    (hlam : 0 < lam) (hsigma : 0 < sigma)
    (hcoeff : 0 ≤ lam - tau * L - lam * sigma)
    (hupdate : ∀ k, x (k + 1) =
      (1 - theta k) • x k + theta k • t (k + 1))
    (hcert : ∀ k, IsDeltaSubgradientOn (eRealFiniteDomain P)
      (eRealFiniteValue P) (g k) (delta k) (t (k + 1)))
    (hinclude : ∀ k, Delta k = g k +
      gradf ((1 - theta k) • x k + theta k • z k) +
      (lam * (theta k) ^ (gamma - 1)) •
        (gradphi (z (k + 1)) - gradphi (z k)))
    (hstop : ∀ k,
      bregman (eRealFiniteValue phi) gradphi (t (k + 1)) (z (k + 1)) +
        (theta k) ^ (1 - gamma) *
          (delta k + (‖t (k + 1)‖ + ((k : ℝ) + 1)) * ‖Delta k‖) / lam ≤
      sigma * bregman (eRealFiniteValue phi) gradphi (t (k + 1)) (z k))
    (hA5 : SourceAlgorithm2A5AlongRun P phi gradf gradphi x z theta lam gamma) :
    Filter.Tendsto (fun k => P (x k) + f (x k)) Filter.atTop
      (nhds (sInf ((fun v => P v + f v) '' Q))) ∧
    ∀ k, ∃ (p b gs residual : E),
      p ∈ eRealFiniteDomain P ∩ interior (eRealFiniteDomain phi) ∧
      b ∈ X ∩ interior (eRealFiniteDomain phi) ∧
      IsDeltaSubgradientOn (eRealFiniteDomain P)
        (eRealFiniteValue P) gs 0 p ∧
      residual = gs +
        gradf ((1 - theta k) • x k + theta k • z k) +
        (lam * (theta k) ^ (gamma - 1)) •
          (gradphi b - gradphi (z k)) ∧
      bregman (eRealFiniteValue phi) gradphi p b +
        (theta k) ^ (1 - gamma) *
          ((0 : ℝ) + (‖p‖ + ((k : ℝ) + 1)) * ‖residual‖) / lam ≤
          sigma * bregman (eRealFiniteValue phi) gradphi p (z k) ∧
      (p ≠ z k → residual ≠ 0)
    :=
  FullRelative.sourceA1A5C_algorithm2_convergence_and_nonzero_steps
    P f phi gradf gradphi Q X x z t g Delta delta theta gamma alpha lam L tau sigma hA hC hx0 ht hz htheta0 htheta htheta1 hgamma halpha hupper hdefect hlam hsigma hcoeff hupdate hcert hinclude hstop hA5

/-- Algorithm 1 under B1--B4, a bounded sequence of reported points, and an optimum attained in Q: both the base sequence x_k and the reported sequence t_k converge to one common optimal point. -/
theorem main_algorithm1_two_sequences_converge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P f phi : E → EReal) (gradf gradphi : E → E)
    (Q X : Set E) (x t g Delta : ℕ → E) (delta : ℕ → ℝ)
    (lam L sigma : ℝ)
    (hA : SourceProblemA1A4 P f phi gradf gradphi Q X L)
    (hlam : 0 < lam) (hsigma : 0 < sigma)
    (hsigmaBound : sigma < (lam - L) / lam)
    (hx : ∀ k, x k ∈ X ∩ interior (eRealFiniteDomain phi))
    (ht : ∀ k, t (k + 1) ∈
      eRealFiniteDomain P ∩ eRealFiniteDomain phi)
    (hcert : ∀ k, IsDeltaSubgradientOn (eRealFiniteDomain P)
      (eRealFiniteValue P) (g k) (delta k) (t (k + 1)))
    (hinclude : ∀ k, Delta k = g k + gradf (x k) +
      lam • (gradphi (x (k + 1)) - gradphi (x k)))
    (hstop : ∀ k,
      delta k / lam +
        bregman (eRealFiniteValue phi) gradphi (t (k + 1)) (x (k + 1)) +
        (‖t (k + 1)‖ + max ((k : ℝ) + 1) ‖t k‖) * ‖Delta k‖ / lam ≤
      sigma * bregman (eRealFiniteValue phi) gradphi (t (k + 1)) (x k))
    (_hA5 : SourceAlgorithm1A5AlongRun P phi gradf gradphi x lam)
    (hB1 : IsClosed (eRealFiniteDomain phi))
    (hB2 : ∀ v ∈ eRealFiniteDomain phi, ∀ a : ℝ,
      Bornology.IsBounded
        {y : E | y ∈ interior (eRealFiniteDomain phi) ∧
          bregman (eRealFiniteValue phi) gradphi v y ≤ a})
    (hB3 : SourceB3 (eRealFiniteDomain phi)
      (eRealFiniteValue phi) gradphi)
    (hB4 : SourceB4 (eRealFiniteDomain phi)
      (eRealFiniteValue phi) gradphi)
    (htBound : Bornology.IsBounded (Set.range t))
    (w : E) (hwQ : w ∈ Q)
    (hwopt : P w + f w = sInf ((fun v => P v + f v) '' Q)) :
    ∃ z : E, z ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi ∧
      P z + f z = sInf ((fun v => P v + f v) '' Q) ∧
      Filter.Tendsto x Filter.atTop (nhds z) ∧
      Filter.Tendsto t Filter.atTop (nhds z)
    :=
  FullRelative.sourceA1A5B_algorithm1_two_sequences_converge_of_Q_optimum
    P f phi gradf gradphi Q X x t g Delta delta lam L sigma hA hlam hsigma hsigmaBound hx ht hcert hinclude hstop _hA5 hB1 hB2 hB3 hB4 htBound w hwQ hwopt

/-- The literal source Algorithm 2 relative rule with σ = 0 and zero residual Δ_k = 0 still gives objective convergence in the extended-real model. -/
theorem main_algorithm2_zero_relative_convergence
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P f phi : E → EReal) (gradf gradphi : E → E)
    (Q X : Set E) (x z t g Delta : ℕ → E)
    (delta theta : ℕ → ℝ)
    (gamma alpha lam L tau : ℝ)
    (hA : SourceProblemA1A4 P f phi gradf gradphi Q X L)
    (hC : RestrictedInertialSmoothnessOn X
      (eRealFiniteDomain P) (eRealFiniteDomain phi)
      (eRealFiniteValue f) (eRealFiniteValue phi)
      gradf gradphi L tau gamma)
    (hx0 : x 0 ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi)
    (ht : ∀ k, t (k + 1) ∈
      eRealFiniteDomain P ∩ eRealFiniteDomain phi)
    (hz : ∀ k, z k ∈ interior (eRealFiniteDomain phi) ∩ X)
    (htheta0 : theta 0 = 1) (htheta : ∀ k, 0 < theta k)
    (htheta1 : ∀ k, theta k ≤ 1) (hgamma : 1 ≤ gamma)
    (halpha : gamma + 1 ≤ alpha)
    (hupper : ∀ k, 1 ≤ k →
      theta k ≤ (alpha - 1) / ((k : ℝ) + alpha - 1))
    (hdefect : ∀ k, 0 ≤ momentumDefect theta gamma k)
    (hlam : 0 < lam)
    (hcoeff : 0 ≤ lam - tau * L)
    (hupdate : ∀ k, x (k + 1) =
      (1 - theta k) • x k + theta k • t (k + 1))
    (hcert : ∀ k, IsDeltaSubgradientOn (eRealFiniteDomain P)
      (eRealFiniteValue P) (g k) (delta k) (t (k + 1)))
    (hinclude : ∀ k, Delta k = g k +
      gradf ((1 - theta k) • x k + theta k • z k) +
      (lam * (theta k) ^ (gamma - 1)) •
        (gradphi (z (k + 1)) - gradphi (z k)))
    (hDelta0 : ∀ k, Delta k = 0)
    (hstop0 : ∀ k,
      bregman (eRealFiniteValue phi) gradphi (t (k + 1)) (z (k + 1)) +
        (theta k) ^ (1 - gamma) * delta k / lam ≤ 0)
    (hA5 : SourceAlgorithm2A5AlongRun P phi gradf gradphi x z theta lam gamma) :
    Filter.Tendsto (fun k => P (x k) + f (x k)) Filter.atTop
      (nhds (sInf ((fun v => P v + f v) '' Q)))
    :=
  FullRelative.sourceA1A5C_algorithm2_zero_relative_convergence
    P f phi gradf gradphi Q X x z t g Delta delta theta gamma alpha lam L tau hA hC hx0 ht hz htheta0 htheta htheta1 hgamma halpha hupper hdefect hlam hcoeff hupdate hcert hinclude hDelta0 hstop0 hA5

/-- Retention for Algorithm 1: a certificate accepted by the source relative rule with zero residual passes the new test unchanged. -/
theorem main_algorithm1_zero_residual_retained
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (δ lam Dnext Dstep σ R : ℝ) (t Δ : E)
    (hΔ : Δ = 0)
    (hold : δ / lam + Dnext ≤ σ * Dstep) :
    δ / lam + Dnext + (‖t‖ + R) * ‖Δ‖ / lam ≤
      σ * Dstep
    :=
  FullRelative.algorithm1_old_relative_accepted
    δ lam Dnext Dstep σ R t Δ hΔ hold

/-- Retention for Algorithm 2: a certificate accepted by the source inertial relative rule with zero residual passes the new test unchanged. -/
theorem main_algorithm2_zero_residual_retained
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (δ lam Dnext Dstep σ R θ γ : ℝ) (t Δ : E)
    (hΔ : Δ = 0)
    (hold : Dnext + θ ^ (1 - γ) * δ / lam ≤ σ * Dstep) :
    Dnext + θ ^ (1 - γ) *
      (δ + (‖t‖ + R) * ‖Δ‖) / lam ≤ σ * Dstep
    :=
  FullRelative.algorithm2_old_relative_accepted
    δ lam Dnext Dstep σ R θ γ t Δ hΔ hold

/-- Attained averaged rate for Algorithm 1: if an optimum w is attained, the objective gap at the average of the reported points t_1, …, t_{n+1} is at most C/(n+1). -/
theorem main_algorithm1_averaged_attained_rate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P f phi : E → EReal) (Q X : Set E)
    (gradf gradphi : E → E)
    (x t g Delta : ℕ → E) (delta : ℕ → ℝ)
    (lam L sigma : ℝ) (hlam : 0 < lam)
    (hsigma : 0 < sigma) (hsigmaBound : sigma < (lam - L) / lam)
    (hPNoBot : ∀ z, P z ≠ ⊥)
    (hfNoBot : ∀ z, f z ≠ ⊥)
    (hphiNoBot : ∀ z, phi z ≠ ⊥)
    (hPConvex : ERealEpigraphConvex P)
    (hfConvex : ERealEpigraphConvex f)
    (hphiConvex : ERealEpigraphConvex phi)
    (hphif : eRealFiniteDomain phi ⊆ eRealFiniteDomain f)
    (hQ : Q = closure (eRealFiniteDomain phi))
    (hSX : eRealFiniteDomain P ∩ eRealFiniteDomain phi ⊆ X)
    (hA4 : (⊥ : EReal) < sInf ((fun z => P z + f z) '' Q))
    (hfGrad : ∀ a ∈ interior (eRealFiniteDomain phi),
      HasFDerivAt (eRealFiniteValue f) (innerSL ℝ (gradf a)) a)
    (hphiGrad : ∀ a ∈ interior (eRealFiniteDomain phi),
      HasFDerivAt (eRealFiniteValue phi) (innerSL ℝ (gradphi a)) a)
    (hxXI : ∀ k, x k ∈ X ∩ interior (eRealFiniteDomain phi))
    (htS : ∀ k, t (k + 1) ∈
      eRealFiniteDomain P ∩ eRealFiniteDomain phi)
    (hcert : ∀ k, IsDeltaSubgradientOn (eRealFiniteDomain P)
      (eRealFiniteValue P) (g k) (delta k) (t (k + 1)))
    (hsmooth : RestrictedRelativeSmoothnessOn X (eRealFiniteDomain phi)
      (eRealFiniteValue f) (eRealFiniteValue phi) gradf gradphi L)
    (hinclude : ∀ k,
      Delta k = g k + gradf (x k) +
        lam • (gradphi (x (k + 1)) - gradphi (x k)))
    (hstop : ∀ k,
      delta k / lam +
        bregman (eRealFiniteValue phi) gradphi (t (k + 1)) (x (k + 1)) +
        (‖t (k + 1)‖ + max ((k : ℝ) + 1) ‖t k‖) * ‖Delta k‖ / lam ≤
      sigma * bregman (eRealFiniteValue phi) gradphi (t (k + 1)) (x k))
    (w : E) (hw : w ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi)
    (hwopt : P w + f w = sInf ((fun z => P z + f z) '' Q)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (P (sourceAverage t n) + f (sourceAverage t n)).toReal -
        (sInf ((fun z => P z + f z) '' Q)).toReal ≤
      C / (n + 1 : ℕ)
    :=
  FullRelative.algorithm1_eReal_averaged_attained_rate
    P f phi Q X gradf gradphi x t g Delta delta lam L sigma hlam hsigma hsigmaBound hPNoBot hfNoBot hphiNoBot hPConvex hfConvex hphiConvex hphif hQ hSX hA4 hfGrad hphiGrad hxXI htS hcert hsmooth hinclude hstop w hw hwopt

/-- Attained rate for Algorithm 2: if an optimum w is attained, the objective gap at x_{n+1} is eventually at most C · ((α-1)/(n+α-1))^γ. -/
theorem main_algorithm2_attained_rate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P f φ : E → EReal) (Q X : Set E)
    (gradf gradφ : E → E)
    (x z t g Δ : ℕ → E) (δ θ : ℕ → ℝ)
    (γ α lam L τ σ : ℝ)
    (hPNoBot : ∀ v, P v ≠ ⊥)
    (hfNoBot : ∀ v, f v ≠ ⊥)
    (hφNoBot : ∀ v, φ v ≠ ⊥)
    (hPConvex : ERealEpigraphConvex P)
    (hfConvex : ERealEpigraphConvex f)
    (hφConvex : ERealEpigraphConvex φ)
    (hφf : eRealFiniteDomain φ ⊆ eRealFiniteDomain f)
    (hQ : Q = closure (eRealFiniteDomain φ))
    (hC : RestrictedInertialSmoothnessOn X
      (eRealFiniteDomain P) (eRealFiniteDomain φ)
      (eRealFiniteValue f) (eRealFiniteValue φ)
      gradf gradφ L τ γ)
    (hA4 : (⊥ : EReal) < sInf ((fun v => P v + f v) '' Q))
    (hfGrad : ∀ y ∈ interior (eRealFiniteDomain φ),
      HasFDerivAt (eRealFiniteValue f) (innerSL ℝ (gradf y)) y)
    (hφGrad : ∀ y ∈ interior (eRealFiniteDomain φ),
      HasFDerivAt (eRealFiniteValue φ) (innerSL ℝ (gradφ y)) y)
    (hx0 : x 0 ∈ eRealFiniteDomain P ∩ eRealFiniteDomain φ)
    (ht : ∀ k, t (k + 1) ∈
      eRealFiniteDomain P ∩ eRealFiniteDomain φ)
    (hz : ∀ k, z k ∈ interior (eRealFiniteDomain φ) ∩ X)
    (hθ0 : θ 0 = 1) (hθ : ∀ k, 0 < θ k)
    (hθ1 : ∀ k, θ k ≤ 1) (hγ : 1 ≤ γ)
    (hα : γ + 1 ≤ α)
    (hupper : ∀ k, 1 ≤ k →
      θ k ≤ (α - 1) / ((k : ℝ) + α - 1))
    (hdefect : ∀ k, 0 ≤ momentumDefect θ γ k)
    (hlam : 0 < lam) (hcoeff : 0 ≤ lam - τ * L - lam * σ)
    (hupdate : ∀ k, x (k + 1) =
      (1 - θ k) • x k + θ k • t (k + 1))
    (hcert : ∀ k, IsDeltaSubgradientOn (eRealFiniteDomain P)
      (eRealFiniteValue P) (g k) (δ k) (t (k + 1)))
    (hinclude : ∀ k, Δ k = g k +
      gradf ((1 - θ k) • x k + θ k • z k) +
      (lam * (θ k) ^ (γ - 1)) •
        (gradφ (z (k + 1)) - gradφ (z k)))
    (hstop : ∀ k,
      bregman (eRealFiniteValue φ) gradφ (t (k + 1)) (z (k + 1)) +
        (θ k) ^ (1 - γ) *
          (δ k + (‖t (k + 1)‖ + ((k : ℝ) + 1)) * ‖Δ k‖) / lam ≤
      σ * bregman (eRealFiniteValue φ) gradφ (t (k + 1)) (z k))
    (w : E) (hw : w ∈
      eRealFiniteDomain P ∩ eRealFiniteDomain φ)
    (hwopt : P w + f w = sInf ((fun v => P v + f v) '' Q)) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n ≥ m,
      (P (x (n + 1)) + f (x (n + 1))).toReal -
        (sInf ((fun v => P v + f v) '' Q)).toReal ≤
          ((α - 1) / ((n : ℝ) + α - 1)) ^ γ * C
    :=
  FullRelative.algorithm2_eReal_attained_rate
    P f φ Q X gradf gradφ x z t g Δ δ θ γ α lam L τ σ hPNoBot hfNoBot hφNoBot hPConvex hfConvex hφConvex hφf hQ hC hA4 hfGrad hφGrad hx0 ht hz hθ0 hθ hθ1 hγ hα hupper hdefect hlam hcoeff hupdate hcert hinclude hstop w hw hwopt

end BregmanResidual
