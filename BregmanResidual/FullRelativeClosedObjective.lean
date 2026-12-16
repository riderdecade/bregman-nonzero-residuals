import BregmanResidual.FullRelativeSequenceConvergence
/-! Proper closed extended-real summands supply the closed finite-objective
sublevels used in the Algorithm 1 cluster proof. -/

namespace FullRelative

theorem lowerSemicontinuous_ereal_add
    {α : Type*} [TopologicalSpace α] (u v : α → EReal)
    (hu : LowerSemicontinuous u) (hv : LowerSemicontinuous v) :
    LowerSemicontinuous (fun z => u z + v z) := by
  intro z
  apply lowerSemicontinuousAt_iff_le_liminf.mpr
  calc
    u z + v z ≤ Filter.liminf u (nhds z) + Filter.liminf v (nhds z) :=
      add_le_add
        (lowerSemicontinuousAt_iff_le_liminf.mp (hu z))
        (lowerSemicontinuousAt_iff_le_liminf.mp (hv z))
    _ ≤ Filter.liminf (fun y => u y + v y) (nhds z) :=
      EReal.le_liminf_add

noncomputable def finiteDomainExtend {E : Type*} (dom : Set E) (g : E → ℝ) :
    E → EReal := by
  classical
  exact fun z => if z ∈ dom then (g z : EReal) else ⊤

theorem closed_finite_sum_sublevel_of_closed_summands
    {E : Type*} [TopologicalSpace E]
    (domP domf : Set E) (P f : E → ℝ)
    (hPclosed : LowerSemicontinuous (finiteDomainExtend domP P))
    (hfclosed : LowerSemicontinuous (finiteDomainExtend domf f))
    (a : ℝ) :
    IsClosed {z : E | z ∈ domP ∩ domf ∧ P z + f z ≤ a} := by
  have hsum := lowerSemicontinuous_ereal_add
    (finiteDomainExtend domP P) (finiteDomainExtend domf f)
    hPclosed hfclosed
  have hclosed := hsum.isClosed_preimage (a : EReal)
  convert hclosed using 1
  ext z
  classical
  by_cases hp : z ∈ domP <;> by_cases hf : z ∈ domf <;>
    simp [finiteDomainExtend, hp, hf, ← EReal.coe_add]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem algorithm1_source_two_sequences_converge_of_closed_summands
    (domP domφ domf X : Set E)
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (x t g Δ : ℕ → E) (δ : ℕ → ℝ)
    (lam L σ : ℝ) (hlam : 0 < lam)
    (hc : 0 < lam - L - lam * σ)
    (hφf : domφ ⊆ domf)
    (hfConvex : ConvexOn ℝ domf f)
    (hφConvex : ConvexOn ℝ domφ φ)
    (hfGrad : ∀ a ∈ interior domφ,
      HasFDerivAt f (innerSL ℝ (gradf a)) a)
    (hφGrad : ∀ a ∈ interior domφ,
      HasFDerivAt φ (innerSL ℝ (gradφ a)) a)
    (hSX : domP ∩ domφ ⊆ X)
    (hbelow : BddBelow
      ((fun z => P z + f z) '' ((domP ∩ domf) ∩ closure domφ)))
    (hxXI : ∀ k, x k ∈ X ∩ interior domφ)
    (htS : ∀ k, t (k + 1) ∈ domP ∩ domφ)
    (hcert : ∀ k, IsDeltaSubgradientOn domP P (g k) (δ k) (t (k + 1)))
    (hsmooth : RestrictedRelativeSmoothnessOn X domφ f φ gradf gradφ L)
    (hinclude : ∀ k,
      Δ k = g k + gradf (x k) +
        lam • (gradφ (x (k + 1)) - gradφ (x k)))
    (hstop : ∀ k,
      δ k / lam + bregman φ gradφ (t (k + 1)) (x (k + 1)) +
        (‖t (k + 1)‖ + max ((k : ℝ) + 1) ‖t k‖) * ‖Δ k‖ / lam ≤
          σ * bregman φ gradφ (t (k + 1)) (x k))
    (hB1 : IsClosed domφ)
    (hB2 : ∀ z ∈ domφ, ∀ α : ℝ,
      Bornology.IsBounded
        {y : E | y ∈ interior domφ ∧ bregman φ gradφ z y ≤ α})
    (hB3 : SourceB3 domφ φ gradφ)
    (hB4 : SourceB4 domφ φ gradφ)
    (hPclosed : LowerSemicontinuous (finiteDomainExtend domP P))
    (hfclosed : LowerSemicontinuous (finiteDomainExtend domf f))
    (htBound : Bornology.IsBounded (Set.range t))
    (w : E) (hwQ : w ∈ (domP ∩ domf) ∩ closure domφ)
    (hwopt : P w + f w =
      sInf ((fun z => P z + f z) ''
        ((domP ∩ domf) ∩ closure domφ))) :
    ∃ z : E, z ∈ domP ∩ domφ ∧
      P z + f z = sInf ((fun z => P z + f z) ''
        ((domP ∩ domf) ∩ closure domφ)) ∧
      Filter.Tendsto x Filter.atTop (nhds z) ∧
      Filter.Tendsto t Filter.atTop (nhds z) := by
  apply algorithm1_source_two_sequences_converge_of_B
    domP domφ domf X P f φ gradf gradφ x t g Δ δ
    lam L σ hlam hc hφf hfConvex hφConvex hfGrad hφGrad
    hSX hbelow hxXI htS hcert hsmooth hinclude hstop
    hB1 hB2 hB3 hB4
  · intro a
    exact closed_finite_sum_sublevel_of_closed_summands
      domP domf P f hPclosed hfclosed a
  · exact htBound
  · exact hwQ
  · exact hwopt

end FullRelative
