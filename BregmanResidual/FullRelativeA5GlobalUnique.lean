import BregmanResidual.FullRelativeA5InertialUnique
namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Once a source subproblem has an interior minimizer, A1 strict
interior convexity rules out every second minimizer, including one on
the boundary of the kernel domain. -/
theorem a5_global_minimizer_unique
    (domP domphi : Set E) (P phi : E → ℝ) (gradphi : E → E)
    (a y d : E) (c : ℝ) (hc : 0 < c)
    (hP : ConvexOn ℝ domP P)
    (hphi : ConvexOn ℝ domphi phi)
    (hstrict : StrictConvexOn ℝ (interior domphi) phi)
    {p q : E}
    (hp : p ∈ domP ∩ interior domphi)
    (hq : q ∈ domP ∩ domphi)
    (hminp : ∀ v ∈ domP ∩ domphi,
      P p + inner ℝ d (p - y) + c * bregman phi gradphi p a ≤
      P v + inner ℝ d (v - y) + c * bregman phi gradphi v a)
    (hminq : ∀ v ∈ domP ∩ domphi,
      P q + inner ℝ d (q - y) + c * bregman phi gradphi q a ≤
      P v + inner ℝ d (v - y) + c * bregman phi gradphi v a) :
    p = q := by
  let m : E := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hmP : m ∈ domP := hP.1 hp.1 hq.1
    (by norm_num) (by norm_num) (by norm_num)
  have hmI : m ∈ interior domphi :=
    hphi.1.combo_interior_self_mem_interior hp.2 hq.2
      (by norm_num) (by norm_num) (by norm_num)
  have hm : m ∈ domP ∩ domphi := ⟨hmP, interior_subset hmI⟩
  have hPm := hP.2 hp.1 hq.1
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hphim := hphi.2 (interior_subset hp.2) hq.2
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hinner : inner ℝ d (m - y) =
      (1 / 2 : ℝ) * inner ℝ d (p - y) +
      (1 / 2 : ℝ) * inner ℝ d (q - y) := by
    simp [m, inner_sub_right, inner_add_right, inner_smul_right]
    ring
  have hbreg : bregman phi gradphi m a ≤
      (1 / 2 : ℝ) * bregman phi gradphi p a +
      (1 / 2 : ℝ) * bregman phi gradphi q a := by
    simp only [smul_eq_mul] at hphim
    unfold bregman
    simp [m, inner_sub_right, inner_add_right, inner_smul_right] at *
    nlinarith
  have heq : P p + inner ℝ d (p - y) + c * bregman phi gradphi p a =
      P q + inner ℝ d (q - y) + c * bregman phi gradphi q a :=
    le_antisymm (hminp q hq) (hminq p ⟨hp.1, interior_subset hp.2⟩)
  have hmp := hminp m hm
  have hmm : ∀ v ∈ domP ∩ domphi,
      P m + inner ℝ d (m - y) + c * bregman phi gradphi m a ≤
      P v + inner ℝ d (v - y) + c * bregman phi gradphi v a := by
    intro v hv
    have hpv := hminp v hv
    simp only [smul_eq_mul] at hPm
    nlinarith [mul_le_mul_of_nonneg_left hbreg hc.le]
  have hpm := a5_interior_minimizer_unique domP domphi P phi gradphi
    a y d c hc hP hphi hstrict hp ⟨hmP, hmI⟩ hminp hmm
  have htwo : p = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • p := by
    rw [← add_smul]
    norm_num
  have hhalf : (1 / 2 : ℝ) • p = (1 / 2 : ℝ) • q := by
    apply add_left_cancel (a := (1 / 2 : ℝ) • p)
    exact htwo.symm.trans hpm
  have hfull := congrArg (fun v : E => (2 : ℝ) • v) hhalf
  simpa [smul_smul] using hfull

end FullRelative
