import BregmanResidual.FullRelativeBTransfer
import BregmanResidual.FullRelativeOptimumValues
/-! Original Algorithm 1 two-sequence convergence under Assumptions A/B,
attainment, bounded reported iterates, and the new nonzero-residual rule. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem algorithm1_source_two_sequences_converge_of_B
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
    (hclosedF : ∀ a : ℝ,
      IsClosed {z : E | z ∈ domP ∩ domf ∧ P z + f z ≤ a})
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
  have hw : w ∈ domP ∩ domφ := by
    refine ⟨hwQ.1.1, ?_⟩
    simpa [hB1.closure_eq] using hwQ.2
  have hmonoW := algorithm1_source_optimum_bregman_eventually_antitone
    domP domφ domf X P f φ gradf gradφ x t g Δ δ
    lam L σ hlam hc.le hφf hfConvex hφConvex
    hfGrad hφGrad hSX hbelow hxXI htS hcert hsmooth
    hinclude hstop w hw hwopt
  have hxBound : Bornology.IsBounded (Set.range x) :=
    eventually_antitone_bregman_bounded_of_B2
      domφ φ gradφ w x (fun k => (hxXI k).2)
      (hB2 w hw.2) hmonoW
  have htShiftBound : Bornology.IsBounded
      (Set.range (fun k => t (k + 1))) := by
    apply htBound.subset
    rintro y ⟨k, rfl⟩
    exact ⟨k + 1, rfl⟩
  have hstepD := algorithm1_source_step_bregman_tendsto_zero_of_optimum
    domP domφ domf X P f φ gradf gradφ x t g Δ δ
    lam L σ hlam hc hφf hfConvex hφConvex hfGrad hφGrad
    hSX hbelow hxXI htS hcert hsmooth hinclude hstop w hw hwopt
  have hFconv := algorithm1_source_last_objective_tendsto_of_optimum
    domP domφ domf X P f φ gradf gradφ x t g Δ δ
    lam L σ hlam hc hφf hfConvex hφConvex hfGrad hφGrad
    hSX hbelow hxXI htS hcert hsmooth hinclude hstop w hw hwopt
  have hcompact : IsCompact (closure (Set.range x)) :=
    hxBound.isCompact_closure
  have hevent : ∀ᶠ k : ℕ in Filter.atTop,
      x k ∈ closure (Set.range x) :=
    Filter.Eventually.of_forall
      (fun k => subset_closure (show x k ∈ Set.range x from ⟨k, rfl⟩))
  obtain ⟨z, hzCompact, hzCluster⟩ :=
    hcompact.exists_mapClusterPt_of_frequently hevent.frequently
  obtain ⟨κ, hκmono, hxSub⟩ := hzCluster.tendsto_subseq
  have hκ : Filter.Tendsto κ Filter.atTop Filter.atTop :=
    hκmono.tendsto_atTop
  have hzopt := source_cluster_optimal_of_B4_closed_sublevels
    domP domφ domf P f φ gradφ hB1 hφf hB4 hclosedF hbelow
    x t (fun k => (hxXI k).2) htS htShiftBound hstepD hFconv
    κ hκ z (by simpa only [Function.comp_def] using hxSub)
  have hmonoZ := algorithm1_source_optimum_bregman_eventually_antitone
    domP domφ domf X P f φ gradf gradφ x t g Δ δ
    lam L σ hlam hc.le hφf hfConvex hφConvex
    hfGrad hφGrad hSX hbelow hxXI htS hcert hsmooth
    hinclude hstop z hzopt.1 hzopt.2
  have hznn (k : ℕ) : 0 ≤ bregman φ gradφ z (x k) := by
    unfold bregman
    have hs := convex_support_of_hasFDerivAt hφConvex
      (interior_subset (hxXI k).2) hzopt.1.2
      (hφGrad (x k) (hxXI k).2)
    linarith
  have hboth := sourceB34_two_sequences_converge_of_cluster
    domφ φ gradφ hB3 hB4 x t
    (fun k => (hxXI k).2) (fun k => (htS k).2)
    hxBound htShiftBound hstepD z hzopt.1.2 hznn hmonoZ
    κ hκ (by simpa only [Function.comp_def] using hxSub)
  refine ⟨z, hzopt.1, hzopt.2, hboth.1, ?_⟩
  exact (Filter.tendsto_add_atTop_iff_nat
    (f := fun k => t k) 1).mp hboth.2

end FullRelative
