import BregmanResidual.FullRelativeExactSubproblem
/-! Nonzero two-point residuals obtained by interpolation from an exact
interior subproblem minimizer. -/

namespace FullRelative

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def interpolatedPoint (p a : E) (ε : ℝ) : E :=
  (1 - ε) • p + ε • a

theorem interpolatedPoint_mem_convex
    {X : Set E} (hX : Convex ℝ X) {p a : E}
    (hp : p ∈ X) (ha : a ∈ X) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    interpolatedPoint p a ε ∈ X := by
  exact hX hp ha (by linarith) hε0 (by ring)

theorem interpolated_error_tendsto_zero
    (φ : E → ℝ) (gradφ : E → E) (p a : E)
    (lam R : ℝ)
    (hφ : ContinuousAt φ p) (hgrad : ContinuousAt gradφ p) :
    Tendsto
      (fun ε : ℝ =>
        bregman φ gradφ p (interpolatedPoint p a ε) +
        (‖p‖ + R) * ‖lam •
          (gradφ (interpolatedPoint p a ε) - gradφ p)‖ / lam)
      (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hb : ContinuousAt (fun ε : ℝ => interpolatedPoint p a ε) 0 := by
    unfold interpolatedPoint
    fun_prop
  have hb0 : interpolatedPoint p a 0 = p := by
    simp [interpolatedPoint]
  have hφb : ContinuousAt (fun ε : ℝ => φ (interpolatedPoint p a ε)) 0 := by
    have hh : ContinuousAt φ (interpolatedPoint p a 0) := by simpa [hb0] using hφ
    exact hh.comp hb
  have hgb : ContinuousAt (fun ε : ℝ => gradφ (interpolatedPoint p a ε)) 0 := by
    have hh : ContinuousAt gradφ (interpolatedPoint p a 0) := by
      simpa [hb0] using hgrad
    exact hh.comp hb
  have hcost : ContinuousAt
      (fun ε : ℝ =>
        bregman φ gradφ p (interpolatedPoint p a ε) +
        (‖p‖ + R) * ‖lam •
          (gradφ (interpolatedPoint p a ε) - gradφ p)‖ / lam) 0 := by
    have hsub : ContinuousAt
        (fun ε : ℝ => p - interpolatedPoint p a ε) 0 := by
      fun_prop (disch := assumption)
    have hinner : ContinuousAt
        (fun ε : ℝ => inner ℝ
          (gradφ (interpolatedPoint p a ε))
          (p - interpolatedPoint p a ε)) 0 := hgb.inner hsub
    have hres : ContinuousAt
        (fun ε : ℝ => lam •
          (gradφ (interpolatedPoint p a ε) - gradφ p)) 0 := by
      convert (hgb.sub continuousAt_const).const_smul lam using 1
    have hnorm := hres.norm
    have hleft : ContinuousAt
        (fun ε : ℝ => φ p - φ (interpolatedPoint p a ε) -
          inner ℝ (gradφ (interpolatedPoint p a ε))
            (p - interpolatedPoint p a ε)) 0 := by
      convert (continuousAt_const.sub hφb).sub hinner using 1
    have hright : ContinuousAt
        (fun ε : ℝ => (‖p‖ + R) *
          ‖lam • (gradφ (interpolatedPoint p a ε) - gradφ p)‖ / lam) 0 := by
      convert (continuousAt_const.mul hnorm).div_const lam using 1
    convert hleft.add hright using 1
    ext ε
    rfl
  have hcost0 :
      bregman φ gradφ p (interpolatedPoint p a 0) +
        (‖p‖ + R) * ‖lam •
          (gradφ (interpolatedPoint p a 0) - gradφ p)‖ / lam = 0 := by
    simp [hb0, bregman]
  simpa [hcost0] using hcost.tendsto

theorem exists_interpolated_strict_acceptance
    (φ : E → ℝ) (gradφ : E → E) (p a : E)
    (lam R σ : ℝ)
    (hφ : ContinuousAt φ p) (hgrad : ContinuousAt gradφ p)
    (hD : 0 < bregman φ gradφ p a) (hσ : 0 < σ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      bregman φ gradφ p (interpolatedPoint p a ε) +
        (‖p‖ + R) * ‖lam •
          (gradφ (interpolatedPoint p a ε) - gradφ p)‖ / lam <
        σ * bregman φ gradφ p a := by
  have hlim := interpolated_error_tendsto_zero φ gradφ p a lam R hφ hgrad
  have hlim' := hlim.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have htarget : 0 < σ * bregman φ gradφ p a := mul_pos hσ hD
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      bregman φ gradφ p (interpolatedPoint p a ε) +
        (‖p‖ + R) * ‖lam •
          (gradφ (interpolatedPoint p a ε) - gradφ p)‖ / lam <
        σ * bregman φ gradφ p a :=
    hlim'.eventually (eventually_lt_nhds htarget)
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨ε, hε⟩ := (hpos.and (hlt.and hsmall)).exists
  exact ⟨ε, hε.1, hε.2.1, hε.2.2⟩

/-- A nonstationary exact A5 subproblem admits an accepted Algorithm 1 pair
with genuinely nonzero inclusion residual and distinct reported/base points. -/
theorem source_nonzero_candidate_algorithm1
    {domP domφ : Set E} {P φ : E → ℝ} {gradφ : E → E}
    {a p gradf : E} {lam R σ : ℝ}
    (hP : ConvexOn ℝ domP P) (hφ : ConvexOn ℝ domφ φ)
    (hstrict : StrictConvexOn ℝ (interior domφ) φ)
    (hpP : p ∈ domP) (hpI : p ∈ interior domφ)
    (haI : a ∈ interior domφ) (hap : p ≠ a)
    (hmin : ∀ z ∈ domP ∩ domφ,
      P p + inner ℝ gradf (p - a) + lam * bregman φ gradφ p a ≤
      P z + inner ℝ gradf (z - a) + lam * bregman φ gradφ z a)
    (hφgrad : ∀ z ∈ interior domφ,
      HasFDerivAt φ (innerSL ℝ (gradφ z)) z)
    (hgradcont : ContinuousAt gradφ p)
    (hlam : 0 < lam) (hσ : 0 < σ) :
    ∃ (ε : ℝ) (b g Δ : E),
      0 < ε ∧ ε < 1 ∧ b = interpolatedPoint p a ε ∧
      b ∈ interior domφ ∧ b ≠ p ∧ Δ ≠ 0 ∧
      IsDeltaSubgradientOn domP P g 0 p ∧
      Δ = g + gradf + lam • (gradφ b - gradφ a) ∧
      bregman φ gradφ p b + (‖p‖ + R) * ‖Δ‖ / lam ≤
        σ * bregman φ gradφ p a := by
  have hD : 0 < bregman φ gradφ p a :=
    strict_bregman_pos hφ hstrict haI hpI hap.symm (hφgrad a haI)
  obtain ⟨ε, hεpos, hεlt, haccept⟩ :=
    exists_interpolated_strict_acceptance φ gradφ p a lam R σ
      (hφgrad p hpI).continuousAt hgradcont hD hσ
  let b := interpolatedPoint p a ε
  let g := -(gradf + lam • (gradφ p - gradφ a))
  let Δ := lam • (gradφ b - gradφ p)
  have hbI : b ∈ interior domφ := by
    change (1 - ε) • p + ε • a ∈ interior domφ
    exact hφ.1.interior hpI haI (by linarith) hεpos.le (by ring)
  have hbne : b ≠ p := by
    have hbform : b = p + ε • (a - p) := by
      simp [b, interpolatedPoint, smul_sub, sub_smul]
      abel
    intro hbeq
    have hz : ε • (a - p) = 0 := by
      rw [hbform] at hbeq
      exact add_left_cancel (show p + ε • (a - p) = p + 0 by simpa using hbeq)
    have haeq : a = p := by
      have := (smul_eq_zero.mp hz).resolve_left hεpos.ne'
      exact sub_eq_zero.mp this
    exact hap haeq.symm
  have hgne : gradφ b ≠ gradφ p :=
    strict_kernel_grad_injective_at_pair hφ hstrict hbI hpI hbne
      (hφgrad b hbI) (hφgrad p hpI)
  have hΔne : Δ ≠ 0 := by
    dsimp [Δ]
    exact smul_ne_zero hlam.ne' (sub_ne_zero.mpr hgne)
  refine ⟨ε, b, g, Δ, hεpos, hεlt, rfl, hbI, hbne, hΔne, ?_, ?_, ?_⟩
  · exact source_exact_subproblem_certificate hP hpP hpI hmin (hφgrad p hpI)
  · dsimp [Δ, g]
    module
  · exact le_of_lt haccept

/-- The same nonstationary interpolation gives a nonzero residual certificate
for Algorithm 2, including the original momentum exponent. -/
theorem source_nonzero_candidate_algorithm2
    {domP domφ : Set E} {P φ : E → ℝ} {gradφ : E → E}
    {a y p gradf : E} {lam θ γ R σ : ℝ}
    (hP : ConvexOn ℝ domP P) (hφ : ConvexOn ℝ domφ φ)
    (hstrict : StrictConvexOn ℝ (interior domφ) φ)
    (hpP : p ∈ domP) (hpI : p ∈ interior domφ)
    (haI : a ∈ interior domφ) (hap : p ≠ a)
    (hmin : ∀ z ∈ domP ∩ domφ,
      P p + inner ℝ gradf (p - y) +
        (lam * θ ^ (γ - 1)) * bregman φ gradφ p a ≤
      P z + inner ℝ gradf (z - y) +
        (lam * θ ^ (γ - 1)) * bregman φ gradφ z a)
    (hφgrad : ∀ z ∈ interior domφ,
      HasFDerivAt φ (innerSL ℝ (gradφ z)) z)
    (hgradcont : ContinuousAt gradφ p)
    (hlam : 0 < lam) (hθ : 0 < θ) (hσ : 0 < σ) :
    ∃ (ε : ℝ) (b g Δ : E),
      0 < ε ∧ ε < 1 ∧ b = interpolatedPoint p a ε ∧
      b ∈ interior domφ ∧ b ≠ p ∧ Δ ≠ 0 ∧
      IsDeltaSubgradientOn domP P g 0 p ∧
      Δ = g + gradf +
        (lam * θ ^ (γ - 1)) • (gradφ b - gradφ a) ∧
      bregman φ gradφ p b +
        θ ^ (1 - γ) * ((0 : ℝ) + (‖p‖ + R) * ‖Δ‖) / lam ≤
        σ * bregman φ gradφ p a := by
  have hpow : 0 < θ ^ (γ - 1) := Real.rpow_pos_of_pos hθ _
  have hβ : 0 < lam * θ ^ (γ - 1) := mul_pos hlam hpow
  have hminA : ∀ z ∈ domP ∩ domφ,
      P p + inner ℝ gradf (p - a) +
        (lam * θ ^ (γ - 1)) * bregman φ gradφ p a ≤
      P z + inner ℝ gradf (z - a) +
        (lam * θ ^ (γ - 1)) * bregman φ gradφ z a := by
    intro z hz
    have hh := hmin z hz
    simp only [inner_sub_right] at *
    linarith
  obtain ⟨ε, b, g, Δ, hεpos, hεlt, hb, hbI, hbne, hΔne,
      hg, hinclude, hstop⟩ :=
    source_nonzero_candidate_algorithm1 hP hφ hstrict hpP hpI haI hap
      hminA hφgrad hgradcont hβ hσ (R := R)
  refine ⟨ε, b, g, Δ, hεpos, hεlt, hb, hbI, hbne, hΔne,
    hg, hinclude, ?_⟩
  have hcoeff : θ ^ (1 - γ) = (θ ^ (γ - 1))⁻¹ := by
    have hexp : 1 - γ = -(γ - 1) := by ring
    rw [hexp, Real.rpow_neg hθ.le]
  calc
    bregman φ gradφ p b +
        θ ^ (1 - γ) * ((0 : ℝ) + (‖p‖ + R) * ‖Δ‖) / lam =
      bregman φ gradφ p b +
        (‖p‖ + R) * ‖Δ‖ / (lam * θ ^ (γ - 1)) := by
          rw [hcoeff]
          simp only [zero_add, div_eq_mul_inv, mul_inv_rev]
          ring
    _ ≤ σ * bregman φ gradφ p a := hstop

end FullRelative
