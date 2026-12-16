import BregmanResidual.FullRelativeSourceA1
namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A1 strict interior convexity makes any interior minimizer of the
source Bregman subproblem unique. The linearization point and kernel
center are arbitrary. -/
theorem a5_interior_minimizer_unique
    (domP domphi : Set E) (P phi : E → ℝ) (gradphi : E → E)
    (a y d : E) (c : ℝ) (hc : 0 < c)
    (hP : ConvexOn ℝ domP P)
    (hphi : ConvexOn ℝ domphi phi)
    (hstrict : StrictConvexOn ℝ (interior domphi) phi)
    {p q : E}
    (hp : p ∈ domP ∩ interior domphi)
    (hq : q ∈ domP ∩ interior domphi)
    (hminp : ∀ v ∈ domP ∩ domphi,
      P p + inner ℝ d (p - y) + c * bregman phi gradphi p a ≤
      P v + inner ℝ d (v - y) + c * bregman phi gradphi v a)
    (hminq : ∀ v ∈ domP ∩ domphi,
      P q + inner ℝ d (q - y) + c * bregman phi gradphi q a ≤
      P v + inner ℝ d (v - y) + c * bregman phi gradphi v a) :
    p = q := by
  by_contra hpq
  let m : E := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hmP : m ∈ domP := hP.1 hp.1 hq.1
    (by norm_num) (by norm_num) (by norm_num)
  have hmI : m ∈ interior domphi := hphi.1.interior hp.2 hq.2
    (by norm_num) (by norm_num) (by norm_num)
  have hm : m ∈ domP ∩ domphi := ⟨hmP, interior_subset hmI⟩
  have hPm := hP.2 hp.1 hq.1
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hphim := hstrict.2 hp.2 hq.2 hpq
    (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hinner : inner ℝ d (m - y) =
      (1 / 2 : ℝ) * inner ℝ d (p - y) +
      (1 / 2 : ℝ) * inner ℝ d (q - y) := by
    simp [m, inner_sub_right, inner_add_right, inner_smul_right]
    ring
  have hbreg : bregman phi gradphi m a <
      (1 / 2 : ℝ) * bregman phi gradphi p a +
      (1 / 2 : ℝ) * bregman phi gradphi q a := by
    simp only [smul_eq_mul] at hphim hPm
    unfold bregman
    simp only [hinner] at *
    simp [m, inner_sub_right, inner_add_right, inner_smul_right] at *
    nlinarith
  have hmp := hminp m hm
  have hmq := hminq m hm
  simp only [smul_eq_mul] at hPm
  nlinarith [mul_lt_mul_of_pos_left hbreg hc]

theorem eReal_a5_algorithm1_minimizer_unique
    {P phi : E → EReal} {gradphi : E → E}
    (hA1 : SourceLegendreA1 phi gradphi (closure (eRealFiniteDomain phi)))
    (hPNoBot : ∀ v, P v ≠ ⊥)
    (hPConvex : ERealEpigraphConvex P)
    {a d : E} {lam : ℝ} (hlam : 0 < lam)
    {p q : E}
    (hp : p ∈ eRealFiniteDomain P ∩ interior (eRealFiniteDomain phi))
    (hq : q ∈ eRealFiniteDomain P ∩ interior (eRealFiniteDomain phi))
    (hminp : ∀ v ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi,
      eRealFiniteValue P p + inner ℝ d (p - a) +
        lam * bregman (eRealFiniteValue phi) gradphi p a ≤
      eRealFiniteValue P v + inner ℝ d (v - a) +
        lam * bregman (eRealFiniteValue phi) gradphi v a)
    (hminq : ∀ v ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi,
      eRealFiniteValue P q + inner ℝ d (q - a) +
        lam * bregman (eRealFiniteValue phi) gradphi q a ≤
      eRealFiniteValue P v + inner ℝ d (v - a) +
        lam * bregman (eRealFiniteValue phi) gradphi v a) : p = q := by
  exact a5_interior_minimizer_unique
    (eRealFiniteDomain P) (eRealFiniteDomain phi)
    (eRealFiniteValue P) (eRealFiniteValue phi) gradphi
    a a d lam hlam
    (eRealEpigraphConvex_finite_rep P hPNoBot hPConvex)
    hA1.finite_convex hA1.strict hp hq hminp hminq

end FullRelative
