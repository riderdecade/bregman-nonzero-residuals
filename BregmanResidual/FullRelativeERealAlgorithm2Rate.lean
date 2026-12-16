import BregmanResidual.FullRelativeERealOptimum
import BregmanResidual.FullRelativeInertialRate
/-! Attained-optimum rate for the original extended-real inertial problem.
Both values in the real gap are finite by the source domain and A4 premises. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem algorithm2_eReal_attained_rate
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
          ((α - 1) / ((n : ℝ) + α - 1)) ^ γ * C := by
  let domP := eRealFiniteDomain P
  let domf := eRealFiniteDomain f
  let domφ := eRealFiniteDomain φ
  let Preal := eRealFiniteValue P
  let freal := eRealFiniteValue f
  let φreal := eRealFiniteValue φ
  have hPc : ConvexOn ℝ domP Preal :=
    eRealEpigraphConvex_finite_rep P hPNoBot hPConvex
  have hfc : ConvexOn ℝ domf freal :=
    eRealEpigraphConvex_finite_rep f hfNoBot hfConvex
  have hφc : ConvexOn ℝ domφ φreal :=
    eRealEpigraphConvex_finite_rep φ hφNoBot hφConvex
  have hA4' : (⊥ : EReal) <
      sInf ((fun v => P v + f v) '' closure domφ) := by
    simpa only [hQ] using hA4
  have hNonempty :
      (closure domφ ∩ (domP ∩ domf)).Nonempty :=
    ⟨w, subset_closure hw.2, hw.1, hφf hw.2⟩
  have hFstar := eReal_source_inf_Q_eq_finite_of_A4
    P f hPNoBot hfNoBot (closure domφ) hNonempty hA4'
  have hBound := eReal_source_lower_bound_of_inf_gt_bot
    (fun v => P v + f v) (closure domφ) hA4'
  have hbelow : BddBelow
      ((fun v => Preal v + freal v) ''
        ((domP ∩ domf) ∩ closure domφ)) := by
    obtain ⟨b, hb⟩ := hBound
    refine ⟨b, ?_⟩
    rintro v ⟨y, hy, rfl⟩
    have heq := eRealFiniteObjective_coe P f hPNoBot hfNoBot y hy.1
    have hh := hb y hy.2
    rw [← heq] at hh
    exact EReal.coe_le_coe_iff.mp hh
  have hset :
      (closure domφ ∩ (domP ∩ domf)) =
        ((domP ∩ domf) ∩ closure domφ) := Set.inter_comm _ _
  rw [hset] at hFstar
  have hwoptReal : Preal w + freal w =
      sInf ((fun v => Preal v + freal v) ''
        ((domP ∩ domf) ∩ closure domφ)) := by
    have hh := (eReal_optimum_iff_finite_representative
      P f (closure domφ) hPNoBot hfNoBot hNonempty hA4'
      w ⟨subset_closure hw.2, hw.1, hφf hw.2⟩).mp
      (by simpa only [hQ] using hwopt)
    change Preal w + freal w =
      sInf ((fun v => Preal v + freal v) ''
        (closure domφ ∩ (domP ∩ domf))) at hh
    rw [hset] at hh
    exact hh
  obtain ⟨m, C, hC, hrate⟩ := algorithm2_source_attained_rate
    domP domφ domf X Preal freal φreal gradf gradφ
    x z t g Δ δ θ γ α lam L τ σ
    hPc hφc hfc hφf hfGrad hφGrad hC hbelow
    hx0 ht hz hθ0 hθ hθ1 hγ hα hupper hdefect
    hlam hcoeff hupdate hcert hinclude hstop w hw hwoptReal
  refine ⟨m, C, hC, ?_⟩
  intro n hn
  have hx : x (n + 1) ∈ domP ∩ domφ :=
    algorithm2_source_x_feasible domP domφ x t θ
      hPc.1 hφc.1 hx0 ht (fun k => (hθ k).le) hθ1 hupdate (n + 1)
  have hvalue := eRealFiniteObjective_coe P f hPNoBot hfNoBot
    (x (n + 1)) ⟨hx.1, hφf hx.2⟩
  have hstarEq :
      ((sInf ((fun v => Preal v + freal v) ''
        ((domP ∩ domf) ∩ closure domφ)) : ℝ) : EReal) =
        sInf ((fun v => P v + f v) '' Q) := by
    rw [hQ]
    exact hFstar.symm
  simpa only [← hvalue, ← hstarEq, EReal.toReal_coe] using hrate n hn

end FullRelative
