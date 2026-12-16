import BregmanResidual.FullRelativeInertialStep
/-! Algorithm 2 source momentum energy and finite telescoping. -/

namespace FullRelative

theorem theta_power_product (θ γ : ℝ) (hθ : 0 < θ) :
    θ * θ ^ (γ - 1) = θ ^ γ := by
  calc
    θ * θ ^ (γ - 1) = θ ^ (1 : ℝ) * θ ^ (γ - 1) := by simp
    _ = θ ^ ((1 : ℝ) + (γ - 1)) := (Real.rpow_add hθ _ _).symm
    _ = θ ^ γ := by congr 1; ring

theorem inertial_energy_step
    (Fx Fxnext Fw Dwz Dwb Dtz θ γ lam L τ σ : ℝ)
    (hθ : 0 < θ) (_hθ1 : θ ≤ 1)
    (hcoeff : 0 ≤ lam - τ * L - lam * σ)
    (hDtz : 0 ≤ Dtz)
    (hstep : Fxnext - (1 - θ) * Fx - θ * Fw ≤
      (θ * (lam * θ ^ (γ - 1))) * (Dwz - Dwb) -
      (θ * (lam * θ ^ (γ - 1)) - τ * L * θ ^ γ -
        θ * (lam * θ ^ (γ - 1)) * σ) * Dtz) :
    θ ^ (-γ) * (Fxnext - Fw) + lam * Dwb ≤
      θ ^ (-γ) * (1 - θ) * (Fx - Fw) + lam * Dwz := by
  have hp : 0 < θ ^ γ := Real.rpow_pos_of_pos hθ _
  have hprod := theta_power_product θ γ hθ
  have hnonneg : 0 ≤
      (lam * θ ^ γ - τ * L * θ ^ γ - lam * θ ^ γ * σ) * Dtz := by
    apply mul_nonneg
    · nlinarith [mul_nonneg hcoeff hp.le]
    · exact hDtz
  have hmain : Fxnext - (1 - θ) * Fx - θ * Fw ≤
      lam * θ ^ γ * (Dwz - Dwb) := by
    rw [show θ * (lam * θ ^ (γ - 1)) = lam * θ ^ γ by
      calc
        _ = lam * (θ * θ ^ (γ - 1)) := by ring
        _ = lam * θ ^ γ := by rw [hprod]] at hstep
    linarith
  have hdiv : (Fxnext - (1 - θ) * Fx - θ * Fw) / (θ ^ γ) ≤
      lam * (Dwz - Dwb) := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [hmain]
  rw [Real.rpow_neg hθ.le]
  simp only [div_eq_mul_inv] at hdiv ⊢
  nlinarith [hdiv]

theorem algorithm2_assumptionsAC_energy_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (domP domφ domf X : Set E)
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (x z b t w g Δ : E) (δ θ γ lam L τ σ R : ℝ)
    (hP : ConvexOn ℝ domP P)
    (hφ : ConvexOn ℝ domφ φ)
    (hf : ConvexOn ℝ domf f) (hφf : domφ ⊆ domf)
    (hfgrad : ∀ y ∈ interior domφ,
      HasFDerivAt f (innerSL ℝ (gradf y)) y)
    (hφgrad : HasFDerivAt φ (innerSL ℝ (gradφ z)) z)
    (hC : RestrictedInertialSmoothnessOn X domP domφ f φ
      gradf gradφ L τ γ)
    (hx : x ∈ domP ∩ domφ) (ht : t ∈ domP ∩ domφ)
    (hwP : w ∈ domP ∩ domφ) (hz : z ∈ interior domφ ∩ X)
    (hlam : 0 < lam) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hcoeff : 0 ≤ lam - τ * L - lam * σ)
    (hw : ‖w‖ ≤ R)
    (hcert : IsDeltaSubgradientOn domP P g δ t)
    (hinclude : Δ = g + gradf ((1 - θ) • x + θ • z) +
      (lam * θ ^ (γ - 1)) • (gradφ b - gradφ z))
    (hstop : bregman φ gradφ t b +
      θ ^ (1 - γ) * (δ + (‖t‖ + R) * ‖Δ‖) / lam ≤
        σ * bregman φ gradφ t z) :
    θ ^ (-γ) *
        ((P ((1 - θ) • x + θ • t) + f ((1 - θ) • x + θ • t)) -
          (P w + f w)) + lam * bregman φ gradφ w b ≤
      θ ^ (-γ) * (1 - θ) *
        ((P x + f x) - (P w + f w)) +
          lam * bregman φ gradφ w z := by
  have hs := convex_support_of_hasFDerivAt hφ
    (interior_subset hz.1) ht.2 hφgrad
  have hD : 0 ≤ bregman φ gradφ t z := by
    unfold bregman
    linarith
  have hstep := algorithm2_assumptionsAC_one_step domP domφ domf X
    P f φ gradf gradφ x z b t w g Δ δ θ γ lam L τ σ R
    hP hφ.1 hf hφf hfgrad hC hx ht hwP hz
    hlam hθ hθ1 hw hcert hinclude hstop
  exact inertial_energy_step (P x + f x)
    (P ((1 - θ) • x + θ • t) + f ((1 - θ) • x + θ • t))
    (P w + f w) (bregman φ gradφ w z) (bregman φ gradφ w b)
    (bregman φ gradφ t z) θ γ lam L τ σ hθ hθ1 hcoeff hD hstep

theorem inertial_energy_reweight
    (Fx Fxnext Fw Fstar Dnow Dnext a b anext : ℝ)
    (hnext : Fstar ≤ Fxnext)
    (hh : 0 ≤ b - anext)
    (hstep : b * (Fxnext - Fw) + Dnext ≤
      a * (Fx - Fw) + Dnow) :
    anext * (Fxnext - Fw) + Dnext ≤
      a * (Fx - Fw) + Dnow + (b - anext) * (Fw - Fstar) := by
  have hnonneg := mul_nonneg hh (sub_nonneg.mpr hnext)
  nlinarith

theorem inertial_energy_finite_telescope
    (A h : ℕ → ℝ) (e : ℝ) (m n : ℕ) (hmn : m ≤ n)
    (hstep : ∀ k, m ≤ k → A (k + 1) ≤ A k + h (k + 1) * e) :
    A n ≤ A m + (Finset.sum (Finset.Ico m n) fun k => h (k + 1)) * e := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
      have hs := hstep n hmn
      rw [Finset.sum_Ico_succ_top hmn]
      nlinarith

end FullRelative
