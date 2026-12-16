import BregmanResidual.FullRelativeSourceBPackage
/-! Under source B1 the closure of the kernel domain is the kernel domain.
Consequently an attained original Q optimum has the feasible-domain
membership required by the Algorithm 1 two-sequence theorem. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem SourceProblemA1A4.Q_optimum_mem_sourceS_of_B1
    {P f phi : E → EReal} {gradf gradphi : E → E}
    {Q X : Set E} {L : ℝ}
    (hA : SourceProblemA1A4 P f phi gradf gradphi Q X L)
    (hB1 : IsClosed (eRealFiniteDomain phi))
    {w : E} (hwQ : w ∈ Q)
    (hwopt : P w + f w = sInf ((fun v => P v + f v) '' Q)) :
    w ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi := by
  have hwphi : w ∈ eRealFiniteDomain phi := by
    simpa only [hA.a1.constraint, hB1.closure_eq] using hwQ
  obtain ⟨v, hvP, hvI⟩ := hA.interior_feasible_phi
  have hvphi : v ∈ eRealFiniteDomain phi := interior_subset hvI
  have hnonempty :
      (Q ∩ (eRealFiniteDomain P ∩ eRealFiniteDomain f)).Nonempty := by
    refine ⟨v, ?_, hvP, hA.phi_domain_in_f hvphi⟩
    rw [hA.a1.constraint]
    exact subset_closure hvphi
  have hcast := eReal_source_inf_Q_eq_finite_of_A4 P f
    hA.p_no_bot hA.f_no_bot Q hnonempty hA.lower
  have hstar_ne_top :
      sInf ((fun v => P v + f v) '' Q) ≠ ⊤ := by
    rw [hcast]
    exact EReal.coe_ne_top _
  have hwF : P w + f w ≠ ⊤ := by
    rw [hwopt]
    exact hstar_ne_top
  have hwfinite : w ∈ eRealFiniteDomain P ∩ eRealFiniteDomain f := by
    rw [← eRealFiniteObjective_domain P f hA.p_no_bot hA.f_no_bot]
    exact hwF
  exact ⟨hwfinite.1, hwphi⟩

end FullRelative
