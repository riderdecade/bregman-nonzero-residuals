import BregmanResidual.FullRelativeConvexSupport
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A convex subproblem minimizer in the differentiability interior supplies
the exact subgradient required by the original two-point inclusion. -/

namespace FullRelative

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exact_subgradient_of_interior_minimizer
    {domP domH : Set E} {P h : E → ℝ} {p : E} {grad : E}
    (hP : ConvexOn ℝ domP P) (hpP : p ∈ domP)
    (hpH : p ∈ interior domH)
    (hmin : ∀ z ∈ domP ∩ domH, P p + h p ≤ P z + h z)
    (hderiv : HasFDerivAt h (innerSL ℝ grad) p) :
    IsDeltaSubgradientOn domP P (-grad) 0 p := by
  refine ⟨le_refl 0, hpP, ?_⟩
  intro w hw
  let line : ℝ →ᵃ[ℝ] E := AffineMap.lineMap p w
  have hline0 : line 0 = p := by simp [line]
  have hline1 : line 1 = w := by simp [line]
  have hlinecont : ContinuousAt line 0 :=
    (AffineMap.hasDerivAt_lineMap (a := p) (b := w) (x := 0)).continuousAt
  have hH : ∀ᶠ t : ℝ in nhds 0, line t ∈ domH := by
    have hmem : domH ∈ nhds (line 0) := by
      rw [hline0]
      exact mem_interior_iff_mem_nhds.mp hpH
    exact hlinecont hmem
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 := by
    exact (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      nhdsWithin_le_nhds
  have hderivline : HasDerivAt (h ∘ line) (inner ℝ grad (w - p)) 0 := by
    have hd : HasFDerivAt h (innerSL ℝ grad) (line 0) := by
      simpa [line] using hderiv
    simpa [line] using hd.comp_hasDerivAt (0 : ℝ)
      (AffineMap.hasDerivAt_lineMap (a := p) (b := w) (x := 0))
  have hlim : Filter.Tendsto
      (fun t : ℝ => (h (line t) - h p) / t)
      (𝓝[>] (0 : ℝ)) (nhds (inner ℝ grad (w - p))) := by
    convert hderivline.tendsto_slope_zero_right using 1 with t
    simp [hline0, div_eq_inv_mul]
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      -(P w - P p) ≤ (h (line t) - h p) / t := by
    filter_upwards [hH.filter_mono nhdsWithin_le_nhds, hpos, hlt]
      with t htH htpos htlt
    have hline : line t = (1 - t) • p + t • w := by
      simp [line, AffineMap.lineMap_apply, smul_sub, sub_smul]
      abel
    have htP : line t ∈ domP := by
      rw [hline]
      exact hP.1 hpP hw (sub_nonneg.mpr htlt.le) htpos.le
        (by ring)
    have hcv := hP.2 hpP hw (sub_nonneg.mpr htlt.le) htpos.le
      (by ring)
    have hm := hmin (line t) ⟨htP, htH⟩
    simp only [smul_eq_mul] at hcv
    rw [← hline] at hcv
    have hdiv : -(P w - P p) ≤ (h (line t) - h p) / t := by
      apply (le_div_iff₀ htpos).mpr
      nlinarith
    exact hdiv
  have hgradbound : -(P w - P p) ≤ inner ℝ grad (w - p) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim hbound
  simpa [inner_neg_left] using
    (show P p - inner ℝ grad (w - p) ≤ P w by linarith)

/-- The source A5 minimizer supplies the exact inclusion certificate at its
interior solution. The minimizer is taken over the original finite domains. -/
theorem source_exact_subproblem_certificate
    {domP domφ : Set E} {P φ : E → ℝ} {gradφ : E → E}
    {a p gradf : E} {lam : ℝ}
    (hP : ConvexOn ℝ domP P) (hpP : p ∈ domP)
    (hpI : p ∈ interior domφ)
    (hmin : ∀ z ∈ domP ∩ domφ,
      P p + inner ℝ gradf (p - a) + lam * bregman φ gradφ p a ≤
      P z + inner ℝ gradf (z - a) + lam * bregman φ gradφ z a)
    (hφgrad : HasFDerivAt φ (innerSL ℝ (gradφ p)) p) :
    IsDeltaSubgradientOn domP P
      (-(gradf + lam • (gradφ p - gradφ a))) 0 p := by
  let h : E → ℝ := fun z =>
    inner ℝ gradf (z - a) + lam * bregman φ gradφ z a
  have hmin' : ∀ z ∈ domP ∩ domφ, P p + h p ≤ P z + h z := by
    intro z hz
    simpa only [h, add_assoc] using hmin z hz
  have hlinear : HasFDerivAt
      (fun z : E => inner ℝ (gradf - lam • gradφ a) z)
      (innerSL ℝ (gradf - lam • gradφ a)) p := by
    exact (innerSL ℝ (gradf - lam • gradφ a)).hasFDerivAt
  have hderiv : HasFDerivAt h
      (innerSL ℝ (gradf + lam • (gradφ p - gradφ a))) p := by
    have hc := ((hφgrad.const_smul lam).add hlinear).add_const
      (-inner ℝ (gradf - lam • gradφ a) a - lam * φ a)
    convert hc using 1
    · funext z
      simp only [h, bregman, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        inner_sub_right, inner_sub_left, real_inner_smul_left]
      ring
    · ext z
      simp only [add_apply, innerSL_apply_apply,
        inner_add_left, inner_sub_left, real_inner_smul_left, smul_eq_mul,
        smul_apply]
      ring
  exact exact_subgradient_of_interior_minimizer hP hpP hpI hmin' hderiv

/-- A5's exact point is accepted by the strengthened Algorithm 1 stopping
test, for every comparator radius. The inclusion residual is exactly zero. -/
theorem source_exact_candidate_passes_algorithm1
    {domP domφ : Set E} {P φ : E → ℝ} {gradφ : E → E}
    {a p gradf : E} {lam σ R : ℝ}
    (hP : ConvexOn ℝ domP P) (hφ : ConvexOn ℝ domφ φ)
    (hpP : p ∈ domP) (hpI : p ∈ interior domφ)
    (haI : a ∈ interior domφ)
    (hmin : ∀ z ∈ domP ∩ domφ,
      P p + inner ℝ gradf (p - a) + lam * bregman φ gradφ p a ≤
      P z + inner ℝ gradf (z - a) + lam * bregman φ gradφ z a)
    (hφgradP : HasFDerivAt φ (innerSL ℝ (gradφ p)) p)
    (hφgradA : HasFDerivAt φ (innerSL ℝ (gradφ a)) a)
    (_hlam : 0 < lam) (hσ : 0 ≤ σ) :
    ∃ g : E,
      IsDeltaSubgradientOn domP P g 0 p ∧
      (0 : E) = g + gradf + lam • (gradφ p - gradφ a) ∧
      (0 : ℝ) / lam + bregman φ gradφ p p +
        (‖p‖ + R) * ‖(0 : E)‖ / lam ≤ σ * bregman φ gradφ p a := by
  let g : E := -(gradf + lam • (gradφ p - gradφ a))
  refine ⟨g, ?_, ?_, ?_⟩
  · exact source_exact_subproblem_certificate hP hpP hpI hmin hφgradP
  · dsimp [g]
    abel
  · have hs := convex_support_of_hasFDerivAt hφ
      (interior_subset haI) (interior_subset hpI) hφgradA
    have hD : 0 ≤ bregman φ gradφ p a := by
      unfold bregman
      linarith
    have hself : bregman φ gradφ p p = 0 := by simp [bregman]
    simpa [hself] using (mul_nonneg hσ hD)

/-- The strict Legendre kernel has strictly positive Bregman divergence
between distinct interior points. -/
theorem strict_bregman_pos
    {domφ : Set E} {φ : E → ℝ} {gradφ : E → E}
    {a p : E} (hφ : ConvexOn ℝ domφ φ)
    (hstrict : StrictConvexOn ℝ (interior domφ) φ)
    (ha : a ∈ interior domφ) (hp : p ∈ interior domφ)
    (hap : a ≠ p)
    (hgrad : HasFDerivAt φ (innerSL ℝ (gradφ a)) a) :
    0 < bregman φ gradφ p a := by
  let m : E := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • p
  have hmI : m ∈ interior domφ := by
    exact hφ.1.interior ha hp
      (by norm_num) (by norm_num) (by norm_num)
  have hs := convex_support_of_hasFDerivAt hφ
    (interior_subset ha) (interior_subset hmI) hgrad
  have hmid := hstrict.2 ha hp
    hap (show (0:ℝ) < 1/2 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num)
    (show (1/2:ℝ) + 1/2 = 1 by norm_num)
  have hlin : inner ℝ (gradφ a) (m - a) =
      (1/2:ℝ) * inner ℝ (gradφ a) (p - a) := by
    simp [m, inner_sub_right, inner_add_right, inner_smul_right]
    ring
  simp only [smul_eq_mul] at hmid
  unfold bregman
  rw [hlin] at hs
  linarith

theorem strict_kernel_grad_injective_at_pair
    {domφ : Set E} {φ : E → ℝ} {gradφ : E → E}
    {a p : E} (hφ : ConvexOn ℝ domφ φ)
    (hstrict : StrictConvexOn ℝ (interior domφ) φ)
    (ha : a ∈ interior domφ) (hp : p ∈ interior domφ)
    (hap : a ≠ p)
    (hgradA : HasFDerivAt φ (innerSL ℝ (gradφ a)) a)
    (hgradP : HasFDerivAt φ (innerSL ℝ (gradφ p)) p) :
    gradφ a ≠ gradφ p := by
  intro heq
  have hpa := strict_bregman_pos hφ hstrict ha hp hap hgradA
  have hap' := strict_bregman_pos hφ hstrict hp ha hap.symm hgradP
  unfold bregman at hpa hap'
  rw [← heq] at hap'
  have hsum : inner ℝ (gradφ a) (p - a) +
      inner ℝ (gradφ a) (a - p) = 0 := by
    rw [show a - p = -(p - a) by abel, inner_neg_right]
    ring
  linarith

/-- The same A5 exact minimizer is accepted by Algorithm 2's original
momentum-scaled two-point rule, with its source coefficient. -/
theorem source_exact_candidate_passes_algorithm2
    {domP domφ : Set E} {P φ : E → ℝ} {gradφ : E → E}
    {a y p gradf : E} {lam θ γ σ R : ℝ}
    (hP : ConvexOn ℝ domP P) (hφ : ConvexOn ℝ domφ φ)
    (hpP : p ∈ domP) (hpI : p ∈ interior domφ)
    (haI : a ∈ interior domφ)
    (hmin : ∀ z ∈ domP ∩ domφ,
      P p + inner ℝ gradf (p - y) +
          (lam * θ ^ (γ - 1)) * bregman φ gradφ p a ≤
      P z + inner ℝ gradf (z - y) +
          (lam * θ ^ (γ - 1)) * bregman φ gradφ z a)
    (hφgradP : HasFDerivAt φ (innerSL ℝ (gradφ p)) p)
    (hφgradA : HasFDerivAt φ (innerSL ℝ (gradφ a)) a)
    (_hlam : 0 < lam) (_hθ : 0 < θ) (hσ : 0 ≤ σ) :
    ∃ g : E,
      IsDeltaSubgradientOn domP P g 0 p ∧
      (0 : E) = g + gradf +
        (lam * θ ^ (γ - 1)) • (gradφ p - gradφ a) ∧
      bregman φ gradφ p p +
        θ ^ (1 - γ) * ((0 : ℝ) + (‖p‖ + R) * ‖(0 : E)‖) / lam ≤
        σ * bregman φ gradφ p a := by
  have hminA : ∀ z ∈ domP ∩ domφ,
      P p + inner ℝ gradf (p - a) +
          (lam * θ ^ (γ - 1)) * bregman φ gradφ p a ≤
      P z + inner ℝ gradf (z - a) +
          (lam * θ ^ (γ - 1)) * bregman φ gradφ z a := by
    intro z hz
    have hh := hmin z hz
    simp only [inner_sub_right] at *
    linarith
  let g : E := -(gradf + (lam * θ ^ (γ - 1)) • (gradφ p - gradφ a))
  refine ⟨g, ?_, ?_, ?_⟩
  · exact source_exact_subproblem_certificate hP hpP hpI hminA hφgradP
  · dsimp [g]
    abel
  · have hs := convex_support_of_hasFDerivAt hφ
      (interior_subset haI) (interior_subset hpI) hφgradA
    have hD : 0 ≤ bregman φ gradφ p a := by
      unfold bregman
      linarith
    have hself : bregman φ gradφ p p = 0 := by simp [bregman]
    simpa [hself] using (mul_nonneg hσ hD)

end FullRelative
