import BregmanResidual.FullRelativeNonzeroCertificate
import Mathlib.Analysis.Convex.Continuous

namespace FullRelative

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Finite-dimensional convexity supplies a local Lipschitz ball for the
kernel at every interior point. -/
theorem convex_kernel_lipschitz_ball
    {dom : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ dom φ)
    {p : E} (hp : p ∈ interior dom) :
    ∃ (K : NNReal) (r : ℝ), 0 < r ∧
      LipschitzOnWith K φ (Metric.ball p r) ∧
      Metric.ball p r ⊆ interior dom := by
  obtain ⟨K, t, ht, hLip⟩ := hφ.locallyLipschitzOn_interior hp
  have hI : interior dom ∈ 𝓝 p := isOpen_interior.mem_nhds hp
  have ht' : t ∈ 𝓝 p := by
    simpa [nhdsWithin_eq_nhds.mpr hI] using ht
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem ht' hI)
  exact ⟨K, r, hr, hLip.mono (fun x hx => (hrsub hx).1),
    fun x hx => (hrsub hx).2⟩

theorem kernel_fderiv_remainder_bound
    {φ : E → ℝ} {grad : E} {p : E}
    (hgrad : HasFDerivAt φ (innerSL ℝ grad) p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : E, ‖w - p‖ < r →
      |φ w - φ p - inner ℝ grad (w - p)| ≤ ε * ‖w - p‖ := by
  have hbound := hgrad.isLittleO.bound hε
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hbound
  refine ⟨r, hr, ?_⟩
  intro w hw
  have hh := hrsub (show w ∈ Metric.ball p r by simpa [Metric.mem_ball, dist_eq_norm] using hw)
  simpa [Real.norm_eq_abs] using hh

theorem normalized_vector_norm_one (v : E) (hv : v ≠ 0) :
    ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)

theorem inner_normalized_vector (v : E) (hv : v ≠ 0) :
    inner ℝ v ((‖v‖⁻¹ : ℝ) • v) = ‖v‖ := by
  rw [inner_smul_right, real_inner_self_eq_norm_sq]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  field_simp

/-- A quantitative continuity estimate for the gradient. The right side
uses only local Lipschitz continuity of the convex function and its
Fréchet remainder at the base point. -/
theorem convex_gradient_local_estimate
    {dom : Set E} {φ : E → ℝ} {gradφ : E → E}
    (hφ : ConvexOn ℝ dom φ)
    (p q : E) (K : NNReal) (r h η s : ℝ)
    (hr : 0 < r) (hh : 0 < h) (hη : 0 ≤ η) (hhs : h < s)
    (hball : Metric.ball p r ⊆ dom)
    (hLip : LipschitzOnWith K φ (Metric.ball p r))
    (hgradq : HasFDerivAt φ (innerSL ℝ (gradφ q)) q)
    (hrem : ∀ w : E, ‖w - p‖ < s →
      |φ w - φ p - inner ℝ (gradφ p) (w - p)| ≤ η * ‖w - p‖)
    (hnear : ‖q - p‖ + h < r) :
    h * ‖gradφ q - gradφ p‖ ≤
      η * h + 2 * (K : ℝ) * ‖q - p‖ := by
  by_cases hv : gradφ q - gradφ p = 0
  · simp [hv]
    positivity
  let d : E := (‖gradφ q - gradφ p‖⁻¹ : ℝ) •
    (gradφ q - gradφ p)
  have hd : ‖d‖ = 1 := normalized_vector_norm_one _ hv
  have hpball : p ∈ Metric.ball p r := by simpa [Metric.mem_ball] using hr
  have hqball : q ∈ Metric.ball p r := by
    have hqp : ‖q - p‖ < r := by linarith
    simpa [Metric.mem_ball, dist_eq_norm] using hqp
  have hplusNorm : ‖h • d‖ = h := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh, hd, mul_one]
  have hpplus : p + h • d ∈ Metric.ball p r := by
    have hpr : h < r := by
      have := norm_nonneg (q - p)
      linarith
    simpa [Metric.mem_ball, dist_eq_norm, hplusNorm] using hpr
  have hqplus : q + h • d ∈ Metric.ball p r := by
    have hnorm : ‖(q + h • d) - p‖ ≤ ‖q - p‖ + h := by
      calc
        ‖(q + h • d) - p‖ = ‖(q - p) + h • d‖ := by congr 1; abel
        _ ≤ ‖q - p‖ + ‖h • d‖ := norm_add_le _ _
        _ = ‖q - p‖ + h := by rw [hplusNorm]
    have hlt : ‖(q + h • d) - p‖ < r := lt_of_le_of_lt hnorm hnear
    simpa [Metric.mem_ball, dist_eq_norm] using hlt
  have hsupp := convex_support_of_hasFDerivAt hφ
    (hball hqball) (hball hqplus) hgradq
  have hsupp' : φ q + h * inner ℝ (gradφ q) d ≤ φ (q + h • d) := by
    simpa [inner_smul_right] using hsupp
  have hlip1 := hLip.norm_sub_le hqplus hpplus
  have hlip2 := hLip.norm_sub_le hqball hpball
  have hlip1' : φ (q + h • d) - φ (p + h • d) ≤
      (K : ℝ) * ‖q - p‖ := by
    have heq : (q + h • d) - (p + h • d) = q - p := by abel
    rw [Real.norm_eq_abs, heq] at hlip1
    exact (le_abs_self _).trans hlip1
  have hlip2' : φ p - φ q ≤ (K : ℝ) * ‖q - p‖ := by
    rw [Real.norm_eq_abs] at hlip2
    simpa only [neg_sub] using (neg_le_abs (φ q - φ p)).trans hlip2
  have hrem' := hrem (p + h • d) (by
    simpa [hplusNorm] using hhs)
  have hremUpper : φ (p + h • d) - φ p -
      h * inner ℝ (gradφ p) d ≤ η * h := by
    have hvec : (p + h • d) - p = h • d := by abel
    rw [hvec, inner_smul_right, hplusNorm] at hrem'
    exact (le_abs_self _).trans hrem'
  have hinner : inner ℝ (gradφ q) d - inner ℝ (gradφ p) d =
      ‖gradφ q - gradφ p‖ := by
    rw [← inner_sub_left]
    exact inner_normalized_vector _ hv
  nlinarith

/-- A convex function differentiable at every interior point has a
continuous gradient there in finite-dimensional Euclidean space. -/
theorem convex_gradient_continuousAt
    {dom : Set E} {φ : E → ℝ} {gradφ : E → E}
    (hφ : ConvexOn ℝ dom φ)
    (hgrad : ∀ z ∈ interior dom,
      HasFDerivAt φ (innerSL ℝ (gradφ z)) z)
    {p : E} (hp : p ∈ interior dom) :
    ContinuousAt gradφ p := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨K, r, hr, hLip, hballI⟩ :=
    convex_kernel_lipschitz_ball hφ hp
  obtain ⟨s, hs, hrem⟩ :=
    kernel_fderiv_remainder_bound (hgrad p hp) (show 0 < ε / 4 by positivity)
  let h : ℝ := min r s / 2
  have hh : 0 < h := by dsimp [h]; positivity
  have hhr : h < r := by
    dsimp [h]
    have hhmin := min_le_left r s
    linarith
  have hhs : h < s := by
    dsimp [h]
    have hhmin := min_le_right r s
    linarith
  have hK : 0 ≤ (K : ℝ) := NNReal.coe_nonneg K
  have hK1 : 0 < (K : ℝ) + 1 := by linarith
  let δ : ℝ := min ((r - h) / 2)
    (ε * h / (8 * ((K : ℝ) + 1)))
  have hδ : 0 < δ := by
    dsimp [δ]
    apply lt_min
    · linarith
    · positivity
  refine ⟨δ, hδ, ?_⟩
  intro q hq
  have hqnorm : ‖q - p‖ < δ := by
    simpa [dist_eq_norm] using hq
  have hnear : ‖q - p‖ + h < r := by
    have hsmall : ‖q - p‖ < (r - h) / 2 :=
      lt_of_lt_of_le hqnorm (min_le_left _ _)
    linarith
  have hqball : q ∈ Metric.ball p r := by
    have hqr : ‖q - p‖ < r := by linarith
    simpa [Metric.mem_ball, dist_eq_norm] using hqr
  have hest := convex_gradient_local_estimate hφ p q K r h (ε / 4) s
    hr hh (by positivity) hhs
    (fun z hz => interior_subset (hballI hz)) hLip
    (hgrad q (hballI hqball)) hrem hnear
  have hqδ : ‖q - p‖ < ε * h / (8 * ((K : ℝ) + 1)) :=
    lt_of_lt_of_le hqnorm (min_le_right _ _)
  have hmult : 8 * ((K : ℝ) + 1) * ‖q - p‖ < ε * h := by
    have hm := mul_lt_mul_of_pos_left hqδ
      (show 0 < 8 * ((K : ℝ) + 1) by positivity)
    have hcancel : 8 * ((K : ℝ) + 1) *
        (ε * h / (8 * ((K : ℝ) + 1))) = ε * h := by
      field_simp
    linarith
  rw [dist_eq_norm]
  have hnorm : 0 ≤ ‖q - p‖ := norm_nonneg _
  have hgradnorm : 0 ≤ ‖gradφ q - gradφ p‖ := norm_nonneg _
  nlinarith

end FullRelative
