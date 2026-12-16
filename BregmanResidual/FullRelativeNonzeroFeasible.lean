import BregmanResidual.FullRelativeNonzeroSource
namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The A3 convex set contains every interpolated accepted base point. -/
theorem interpolated_candidate_mem_source_X
    {X domP domφ : Set E} {p a b : E} {ε : ℝ}
    (hX : Convex ℝ X) (hSX : domP ∩ domφ ⊆ X)
    (hpP : p ∈ domP) (hpI : p ∈ interior domφ)
    (haX : a ∈ X)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hb : b = interpolatedPoint p a ε)
    (hbI : b ∈ interior domφ) :
    b ∈ X ∩ interior domφ := by
  refine ⟨?_, hbI⟩
  rw [hb]
  exact interpolatedPoint_mem_convex hX
    (hSX ⟨hpP, interior_subset hpI⟩) haX hε0.le hε1.le

/-- The Algorithm 1 nonzero certificate satisfies the original X output
condition as well as the exact two-point stopping rule. -/
theorem source_nonzero_candidate_algorithm1_X_of_A1
    {X domP domφ : Set E} {P φ : E → ℝ} {gradφ : E → E}
    {a p gradf : E} {lam R σ : ℝ}
    (hX : Convex ℝ X) (hSX : domP ∩ domφ ⊆ X)
    (hP : ConvexOn ℝ domP P) (hφ : ConvexOn ℝ domφ φ)
    (hstrict : StrictConvexOn ℝ (interior domφ) φ)
    (hpP : p ∈ domP) (hpI : p ∈ interior domφ)
    (haX : a ∈ X) (haI : a ∈ interior domφ) (hap : p ≠ a)
    (hmin : ∀ z ∈ domP ∩ domφ,
      P p + inner ℝ gradf (p - a) + lam * bregman φ gradφ p a ≤
      P z + inner ℝ gradf (z - a) + lam * bregman φ gradφ z a)
    (hφgrad : ∀ z ∈ interior domφ,
      HasFDerivAt φ (innerSL ℝ (gradφ z)) z)
    (hlam : 0 < lam) (hσ : 0 < σ) :
    ∃ (ε : ℝ) (b g Δ : E),
      0 < ε ∧ ε < 1 ∧ b = interpolatedPoint p a ε ∧
      b ∈ X ∩ interior domφ ∧ b ≠ p ∧ Δ ≠ 0 ∧
      IsDeltaSubgradientOn domP P g 0 p ∧
      Δ = g + gradf + lam • (gradφ b - gradφ a) ∧
      bregman φ gradφ p b + (‖p‖ + R) * ‖Δ‖ / lam ≤
        σ * bregman φ gradφ p a := by
  obtain ⟨ε, b, g, Δ, hε0, hε1, hb, hbI, hbne, hΔne, hg,
    hinc, hstop⟩ := source_nonzero_candidate_algorithm1_of_A1
      hP hφ hstrict hpP hpI haI hap hmin hφgrad hlam hσ (R := R)
  have hbXI := interpolated_candidate_mem_source_X hX hSX
    hpP hpI haX hε0 hε1 hb hbI
  exact ⟨ε, b, g, Δ, hε0, hε1, hb, hbXI, hbne, hΔne,
    hg, hinc, hstop⟩

/-- The inertial Algorithm 2 nonzero certificate also keeps its
reported Bregman base point in the source set X. -/
theorem source_nonzero_candidate_algorithm2_X_of_A1
    {X domP domφ : Set E} {P φ : E → ℝ} {gradφ : E → E}
    {a y p gradf : E} {lam θ γ R σ : ℝ}
    (hX : Convex ℝ X) (hSX : domP ∩ domφ ⊆ X)
    (hP : ConvexOn ℝ domP P) (hφ : ConvexOn ℝ domφ φ)
    (hstrict : StrictConvexOn ℝ (interior domφ) φ)
    (hpP : p ∈ domP) (hpI : p ∈ interior domφ)
    (haX : a ∈ X) (haI : a ∈ interior domφ) (hap : p ≠ a)
    (hmin : ∀ z ∈ domP ∩ domφ,
      P p + inner ℝ gradf (p - y) +
        (lam * θ ^ (γ - 1)) * bregman φ gradφ p a ≤
      P z + inner ℝ gradf (z - y) +
        (lam * θ ^ (γ - 1)) * bregman φ gradφ z a)
    (hφgrad : ∀ z ∈ interior domφ,
      HasFDerivAt φ (innerSL ℝ (gradφ z)) z)
    (hlam : 0 < lam) (hθ : 0 < θ) (hσ : 0 < σ) :
    ∃ (ε : ℝ) (b g Δ : E),
      0 < ε ∧ ε < 1 ∧ b = interpolatedPoint p a ε ∧
      b ∈ X ∩ interior domφ ∧ b ≠ p ∧ Δ ≠ 0 ∧
      IsDeltaSubgradientOn domP P g 0 p ∧
      Δ = g + gradf +
        (lam * θ ^ (γ - 1)) • (gradφ b - gradφ a) ∧
      bregman φ gradφ p b +
        θ ^ (1 - γ) * ((0 : ℝ) + (‖p‖ + R) * ‖Δ‖) / lam ≤
        σ * bregman φ gradφ p a := by
  obtain ⟨ε, b, g, Δ, hε0, hε1, hb, hbI, hbne, hΔne, hg,
    hinc, hstop⟩ := source_nonzero_candidate_algorithm2_of_A1
      hP hφ hstrict hpP hpI haI hap hmin hφgrad hlam hθ hσ (R := R)
  have hbXI := interpolated_candidate_mem_source_X hX hSX
    hpP hpI haX hε0 hε1 hb hbI
  exact ⟨ε, b, g, Δ, hε0, hε1, hb, hbXI, hbne, hΔne,
    hg, hinc, hstop⟩

end FullRelative
