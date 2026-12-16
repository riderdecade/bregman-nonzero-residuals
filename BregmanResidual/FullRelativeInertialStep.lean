import BregmanResidual.FullRelativeConvexSupport
/-! The source Algorithm 2 two-point inertial comparator calculation, before
the relative stopping test absorbs the nonzero inclusion residual. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Source Assumption C, equation (4.1), on the original finite domains. -/
def RestrictedInertialSmoothnessOn
    (X domP domφ : Set E) (f φ : E → ℝ)
    (gradf gradφ : E → E) (L τ γ : ℝ) : Prop :=
  0 < τ ∧ 1 ≤ γ ∧
  ∀ x ∈ domP ∩ domφ, ∀ t ∈ domP ∩ domφ,
    ∀ z ∈ interior domφ ∩ X, ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      bregman f gradf ((1 - θ) • x + θ • t)
        ((1 - θ) • x + θ • z) ≤
        τ * L * θ ^ γ * bregman φ gradφ t z

theorem assumptionC_at_inertial_step
    {X domP domφ : Set E} {f φ : E → ℝ}
    {gradf gradφ : E → E} {L τ γ θ : ℝ}
    {x z t : E}
    (hC : RestrictedInertialSmoothnessOn X domP domφ f φ
      gradf gradφ L τ γ)
    (hx : x ∈ domP ∩ domφ) (ht : t ∈ domP ∩ domφ)
    (hz : z ∈ interior domφ ∩ X)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    f ((1 - θ) • x + θ • t) ≤
      f ((1 - θ) • x + θ • z) +
      inner ℝ (gradf ((1 - θ) • x + θ • z))
        (((1 - θ) • x + θ • t) - ((1 - θ) • x + θ • z)) +
      (τ * L * θ ^ γ) * bregman φ gradφ t z := by
  have hh := hC.2.2 x hx t ht z hz θ hθ hθ1
  unfold bregman at hh
  unfold bregman
  linarith

theorem inertial_two_point_comparator
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (x y z b t w g Δ : E) (δ θ β η : ℝ)
    (hPconv : P ((1 - θ) • x + θ • t) ≤
      (1 - θ) * P x + θ * P t)
    (hfX : f y + inner ℝ (gradf y) (x - y) ≤ f x)
    (hfW : f y + inner ℝ (gradf y) (w - y) ≤ f w)
    (hC : f ((1 - θ) • x + θ • t) ≤
      f y + inner ℝ (gradf y) (((1 - θ) • x + θ • t) - y) +
        η * bregman φ gradφ t z)
    (hsub : P t - P w ≤ inner ℝ g (t - w) + δ)
    (hinclude : Δ = g + gradf y + β • (gradφ b - gradφ z))
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (P ((1 - θ) • x + θ • t) + f ((1 - θ) • x + θ • t)) -
      (1 - θ) * (P x + f x) - θ * (P w + f w) ≤
      θ * β * (bregman φ gradφ w z - bregman φ gradφ w b) -
      (θ * β - η) * bregman φ gradφ t z +
      θ * β * bregman φ gradφ t b +
      θ * (δ + inner ℝ Δ (t - w)) := by
  have hfour := bregman_four_point φ gradφ z b t w
  have hres : inner ℝ (g + gradf y) (t - w) =
      inner ℝ Δ (t - w) - β * inner ℝ (gradφ b - gradφ z) (t - w) := by
    rw [hinclude]
    simp [inner_add_left, inner_smul_left]
  have hsplit :
      inner ℝ (gradf y) (((1 - θ) • x + θ • t) - y) =
        (1 - θ) * inner ℝ (gradf y) (x - y) +
          θ * inner ℝ (gradf y) (t - y) := by
    have hvec : ((1 - θ) • x + θ • t) - y =
        (1 - θ) • (x - y) + θ • (t - y) := by
      simp [smul_sub]
      module
    rw [hvec, inner_add_right, inner_smul_right, inner_smul_right]
  rw [hfour] at hres
  simp only [inner_add_left] at hres
  have hgradidentity : inner ℝ (gradf y) (t - y) =
      inner ℝ (gradf y) (w - y) + inner ℝ (gradf y) (t - w) := by
    rw [show t - y = (w - y) + (t - w) by abel, inner_add_right]
  have hxscaled := mul_le_mul_of_nonneg_left hfX (by linarith : 0 ≤ 1 - θ)
  have hwscaled := mul_le_mul_of_nonneg_left hfW hθ0
  have hsubscaled := mul_le_mul_of_nonneg_left hsub hθ0
  nlinarith [hPconv, hxscaled, hwscaled, hC, hsubscaled]

theorem inertial_two_point_descent_scaled
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (x y z b t w g Δ : E) (δ θ β η σ R : ℝ)
    (hw : ‖w‖ ≤ R)
    (hPconv : P ((1 - θ) • x + θ • t) ≤
      (1 - θ) * P x + θ * P t)
    (hfX : f y + inner ℝ (gradf y) (x - y) ≤ f x)
    (hfW : f y + inner ℝ (gradf y) (w - y) ≤ f w)
    (hC : f ((1 - θ) • x + θ • t) ≤
      f y + inner ℝ (gradf y) (((1 - θ) • x + θ • t) - y) +
        η * bregman φ gradφ t z)
    (hsub : P t - P w ≤ inner ℝ g (t - w) + δ)
    (hinclude : Δ = g + gradf y + β • (gradφ b - gradφ z))
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hstop : δ + β * bregman φ gradφ t b +
      (‖t‖ + R) * ‖Δ‖ ≤ β * σ * bregman φ gradφ t z) :
    (P ((1 - θ) • x + θ • t) + f ((1 - θ) • x + θ • t)) -
      (1 - θ) * (P x + f x) - θ * (P w + f w) ≤
      θ * β * (bregman φ gradφ w z - bregman φ gradφ w b) -
      (θ * β - η - θ * β * σ) * bregman φ gradφ t z := by
  have hbase := inertial_two_point_comparator P f φ gradf gradφ
    x y z b t w g Δ δ θ β η hPconv hfX hfW hC hsub hinclude hθ0 hθ1
  have hres := residual_inner_le Δ t w R hw
  have hresScaled := mul_le_mul_of_nonneg_left hres hθ0
  have hstopScaled := mul_le_mul_of_nonneg_left hstop hθ0
  nlinarith

theorem algorithm2_source_rule_implies_scaled
    (Dtb Dtz δ residual lam θ γ σ : ℝ)
    (hlam : 0 < lam) (hθ : 0 < θ)
    (hstop : Dtb + θ ^ (1 - γ) * (δ + residual) / lam ≤ σ * Dtz) :
    δ + (lam * θ ^ (γ - 1)) * Dtb + residual ≤
      (lam * θ ^ (γ - 1)) * σ * Dtz := by
  have hpow : 0 < θ ^ (γ - 1) := Real.rpow_pos_of_pos hθ _
  have hβ : 0 < lam * θ ^ (γ - 1) := mul_pos hlam hpow
  have hpowprod : θ ^ (γ - 1) * θ ^ (1 - γ) = 1 := by
    rw [← Real.rpow_add hθ]
    simp
  have hscaled := mul_le_mul_of_nonneg_left hstop hβ.le
  have hcoeff : (lam * θ ^ (γ - 1)) * (θ ^ (1 - γ) / lam) = 1 := by
    calc
      _ = θ ^ (γ - 1) * θ ^ (1 - γ) := by field_simp [ne_of_gt hlam]
      _ = 1 := hpowprod
  have hident : (lam * θ ^ (γ - 1)) *
      (Dtb + θ ^ (1 - γ) * (δ + residual) / lam) =
      (lam * θ ^ (γ - 1)) * Dtb + (δ + residual) := by
    calc
      _ = (lam * θ ^ (γ - 1)) * Dtb +
          ((lam * θ ^ (γ - 1)) * (θ ^ (1 - γ) / lam)) *
            (δ + residual) := by ring
      _ = _ := by rw [hcoeff]; ring
  rw [hident] at hscaled
  nlinarith

theorem algorithm2_source_two_point_descent
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (x y z b t w g Δ : E) (δ θ γ lam η σ R : ℝ)
    (hlam : 0 < lam) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hw : ‖w‖ ≤ R)
    (hPconv : P ((1 - θ) • x + θ • t) ≤
      (1 - θ) * P x + θ * P t)
    (hfX : f y + inner ℝ (gradf y) (x - y) ≤ f x)
    (hfW : f y + inner ℝ (gradf y) (w - y) ≤ f w)
    (hC : f ((1 - θ) • x + θ • t) ≤
      f y + inner ℝ (gradf y) (((1 - θ) • x + θ • t) - y) +
        η * bregman φ gradφ t z)
    (hsub : P t - P w ≤ inner ℝ g (t - w) + δ)
    (hinclude : Δ = g + gradf y +
      (lam * θ ^ (γ - 1)) • (gradφ b - gradφ z))
    (hstop : bregman φ gradφ t b +
      θ ^ (1 - γ) * (δ + (‖t‖ + R) * ‖Δ‖) / lam ≤
        σ * bregman φ gradφ t z) :
    (P ((1 - θ) • x + θ • t) + f ((1 - θ) • x + θ • t)) -
      (1 - θ) * (P x + f x) - θ * (P w + f w) ≤
      (θ * (lam * θ ^ (γ - 1))) *
        (bregman φ gradφ w z - bregman φ gradφ w b) -
      (θ * (lam * θ ^ (γ - 1)) - η -
        θ * (lam * θ ^ (γ - 1)) * σ) * bregman φ gradφ t z := by
  have hscaled := algorithm2_source_rule_implies_scaled
    (bregman φ gradφ t b) (bregman φ gradφ t z) δ
    ((‖t‖ + R) * ‖Δ‖) lam θ γ σ hlam hθ hstop
  exact inertial_two_point_descent_scaled P f φ gradf gradφ
    x y z b t w g Δ δ θ (lam * θ ^ (γ - 1)) η σ R
    hw hPconv hfX hfW hC hsub hinclude hθ.le hθ1 hscaled

theorem algorithm2_assumptionsAC_one_step
    (domP domφ domf X : Set E)
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (x z b t w g Δ : E) (δ θ γ lam L τ σ R : ℝ)
    (hP : ConvexOn ℝ domP P) (hφ : Convex ℝ domφ)
    (hf : ConvexOn ℝ domf f) (hφf : domφ ⊆ domf)
    (hfgrad : ∀ y ∈ interior domφ,
      HasFDerivAt f (innerSL ℝ (gradf y)) y)
    (hC : RestrictedInertialSmoothnessOn X domP domφ f φ
      gradf gradφ L τ γ)
    (hx : x ∈ domP ∩ domφ) (ht : t ∈ domP ∩ domφ)
    (hwP : w ∈ domP ∩ domφ) (hz : z ∈ interior domφ ∩ X)
    (hlam : 0 < lam) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hw : ‖w‖ ≤ R)
    (hcert : IsDeltaSubgradientOn domP P g δ t)
    (hinclude : Δ = g + gradf ((1 - θ) • x + θ • z) +
      (lam * θ ^ (γ - 1)) • (gradφ b - gradφ z))
    (hstop : bregman φ gradφ t b +
      θ ^ (1 - γ) * (δ + (‖t‖ + R) * ‖Δ‖) / lam ≤
        σ * bregman φ gradφ t z) :
    (P ((1 - θ) • x + θ • t) + f ((1 - θ) • x + θ • t)) -
      (1 - θ) * (P x + f x) - θ * (P w + f w) ≤
      (θ * (lam * θ ^ (γ - 1))) *
        (bregman φ gradφ w z - bregman φ gradφ w b) -
      (θ * (lam * θ ^ (γ - 1)) - τ * L * θ ^ γ -
        θ * (lam * θ ^ (γ - 1)) * σ) * bregman φ gradφ t z := by
  let y : E := (1 - θ) • x + θ • z
  have hyI : y ∈ interior domφ := by
    exact hφ.combo_self_interior_mem_interior hx.2 hz.1
      (by linarith) hθ (by ring)
  have hPconv : P ((1 - θ) • x + θ • t) ≤
      (1 - θ) * P x + θ * P t := by
    simpa only [smul_eq_mul] using
      hP.2 hx.1 ht.1 (by linarith : 0 ≤ 1 - θ) hθ.le (by ring)
  have hfX : f y + inner ℝ (gradf y) (x - y) ≤ f x :=
    convex_support_of_hasFDerivAt hf (hφf (interior_subset hyI))
      (hφf hx.2) (hfgrad y hyI)
  have hfW : f y + inner ℝ (gradf y) (w - y) ≤ f w :=
    convex_support_of_hasFDerivAt hf (hφf (interior_subset hyI))
      (hφf hwP.2) (hfgrad y hyI)
  have hCstep := assumptionC_at_inertial_step hC hx ht hz hθ hθ1
  have hsub := delta_subgradient_comparator hcert hwP.1
  exact algorithm2_source_two_point_descent P f φ gradf gradφ
    x y z b t w g Δ δ θ γ lam (τ * L * θ ^ γ) σ R
    hlam hθ hθ1 hw hPconv hfX hfW hCstep hsub hinclude hstop

end FullRelative
