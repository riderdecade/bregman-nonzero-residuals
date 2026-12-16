import BregmanResidual.FullRelativeERealOptimum
import BregmanResidual.FullRelativeAlgorithm1Resolution
/-! All three source Algorithm 1 last-objective alternatives with the
original extended-real objective and exact `inf_Q`. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem algorithm1_eReal_last_objective_by_cases
    (P f φ : E → EReal) (Q X : Set E)
    (gradf gradφ : E → E)
    (x t g Δ : ℕ → E) (δ : ℕ → ℝ)
    (lam L σ : ℝ) (hlam : 0 < lam)
    (hσ : 0 < σ) (hσbound : σ < (lam - L) / lam)
    (hPNoBot : ∀ z, P z ≠ ⊥)
    (hfNoBot : ∀ z, f z ≠ ⊥)
    (hφNoBot : ∀ z, φ z ≠ ⊥)
    (hPConvex : ERealEpigraphConvex P)
    (hfConvex : ERealEpigraphConvex f)
    (hφConvex : ERealEpigraphConvex φ)
    (hφf : eRealFiniteDomain φ ⊆ eRealFiniteDomain f)
    (hQ : Q = closure (eRealFiniteDomain φ))
    (hSX : eRealFiniteDomain P ∩ eRealFiniteDomain φ ⊆ X)
    (v : E) (hvP : v ∈ eRealFiniteDomain P)
    (hvI : v ∈ interior (eRealFiniteDomain φ))
    (hA4 : (⊥ : EReal) < sInf ((fun z => P z + f z) '' Q))
    (hfGrad : ∀ a ∈ interior (eRealFiniteDomain φ),
      HasFDerivAt (eRealFiniteValue f) (innerSL ℝ (gradf a)) a)
    (hφGrad : ∀ a ∈ interior (eRealFiniteDomain φ),
      HasFDerivAt (eRealFiniteValue φ) (innerSL ℝ (gradφ a)) a)
    (hxXI : ∀ k, x k ∈ X ∩ interior (eRealFiniteDomain φ))
    (ht0 : t 0 ∈ eRealFiniteDomain P ∩ eRealFiniteDomain φ)
    (htS : ∀ k, t (k + 1) ∈
      eRealFiniteDomain P ∩ eRealFiniteDomain φ)
    (hcert : ∀ k, IsDeltaSubgradientOn (eRealFiniteDomain P)
      (eRealFiniteValue P) (g k) (δ k) (t (k + 1)))
    (hsmooth : RestrictedRelativeSmoothnessOn X (eRealFiniteDomain φ)
      (eRealFiniteValue f) (eRealFiniteValue φ) gradf gradφ L)
    (hinclude : ∀ k, Δ k = g k + gradf (x k) +
      lam • (gradφ (x (k + 1)) - gradφ (x k)))
    (hstop : ∀ k,
      δ k / lam +
        bregman (eRealFiniteValue φ) gradφ (t (k + 1)) (x (k + 1)) +
        (‖t (k + 1)‖ + max ((k : ℝ) + 1) ‖t k‖) * ‖Δ k‖ / lam ≤
          σ * bregman (eRealFiniteValue φ) gradφ (t (k + 1)) (x k))
    (hbranch :
      (∃ w ∈ eRealFiniteDomain P ∩ eRealFiniteDomain φ,
        P w + f w = sInf ((fun z => P z + f z) '' Q)) ∨
      σ ≤ (lam - L) / (2 * lam) ∨
      Filter.Tendsto (fun n : ℕ => Finset.sum (Finset.Ico 0 (n + 1))
        (fun k => (k : ℝ) *
          bregman (eRealFiniteValue φ) gradφ
            (t (k + 1)) (x (k + 1))) /
            (n + 1 : ℕ)) Filter.atTop (nhds (0 : ℝ))) :
    Filter.Tendsto (fun k => P (t k) + f (t k)) Filter.atTop
      (nhds (sInf ((fun z => P z + f z) '' Q))) := by
  let domP := eRealFiniteDomain P
  let domf := eRealFiniteDomain f
  let domφ := eRealFiniteDomain φ
  let Preal := eRealFiniteValue P
  let freal := eRealFiniteValue f
  let φreal := eRealFiniteValue φ
  have hPc : ConvexOn ℝ domP Preal :=
    eRealEpigraphConvex_finite_rep P hPNoBot hPConvex
  have hfc : ConvexOn ℝ domf freal :=
    eRealEpigraphConvex_finite_rep f hfNoBot hfConvex
  have hφc : ConvexOn ℝ domφ φreal :=
    eRealEpigraphConvex_finite_rep φ hφNoBot hφConvex
  have hA4' : (⊥ : EReal) <
      sInf ((fun z => P z + f z) '' closure domφ) := by
    simpa only [hQ] using hA4
  have hNonempty :
      (closure domφ ∩ (domP ∩ domf)).Nonempty :=
    ⟨v, subset_closure (interior_subset hvI), hvP,
      hφf (interior_subset hvI)⟩
  have hFstar := eReal_source_inf_Q_eq_finite_of_A4
    P f hPNoBot hfNoBot (closure domφ) hNonempty hA4'
  have hBound := eReal_source_lower_bound_of_inf_gt_bot
    (fun z => P z + f z) (closure domφ) hA4'
  have hbelow : BddBelow
      ((fun z => Preal z + freal z) ''
        ((domP ∩ domf) ∩ closure domφ)) := by
    obtain ⟨b, hb⟩ := hBound
    refine ⟨b, ?_⟩
    rintro z ⟨y, hy, rfl⟩
    have heq := eRealFiniteObjective_coe P f hPNoBot hfNoBot y hy.1
    have hh := hb y hy.2
    rw [← heq] at hh
    exact EReal.coe_le_coe_iff.mp hh
  have hset :
      (closure domφ ∩ (domP ∩ domf)) =
        ((domP ∩ domf) ∩ closure domφ) := Set.inter_comm _ _
  rw [hset] at hFstar
  have hbranchReal :
      (∃ w ∈ domP ∩ domφ,
        Preal w + freal w = sInf ((fun z => Preal z + freal z) ''
          ((domP ∩ domf) ∩ closure domφ))) ∨
      σ ≤ (lam - L) / (2 * lam) ∨
      Filter.Tendsto (fun n : ℕ => Finset.sum (Finset.Ico 0 (n + 1))
        (fun k => (k : ℝ) *
          bregman φreal gradφ (t (k + 1)) (x (k + 1))) /
            (n + 1 : ℕ)) Filter.atTop (nhds (0 : ℝ)) := by
    rcases hbranch with ⟨w, hw, hopt⟩ | hsmall | hweighted
    · left
      refine ⟨w, hw, ?_⟩
      have hwQ : w ∈ closure domφ ∩ (domP ∩ domf) :=
        ⟨subset_closure hw.2, hw.1, hφf hw.2⟩
      have hh := (eReal_optimum_iff_finite_representative
        P f (closure domφ) hPNoBot hfNoBot hNonempty hA4' w hwQ).mp
        (by simpa only [hQ] using hopt)
      change Preal w + freal w =
        sInf ((fun z => Preal z + freal z) ''
          (closure domφ ∩ (domP ∩ domf))) at hh
      rw [hset] at hh
      exact hh
    · exact Or.inr (Or.inl hsmall)
    · exact Or.inr (Or.inr hweighted)
  have hreal := algorithm1_source_last_objective_by_cases
    domP domφ domf X Preal freal φreal gradf gradφ
    x t g Δ δ lam L σ hlam hσ hσbound hφf
    hPc hfc hφc hfGrad hφGrad hSX v hvP hvI
    hbelow hxXI ht0 htS hcert hsmooth hinclude hstop hbranchReal
  have hvalue (k : ℕ) :
      ((Preal (t k) + freal (t k) : ℝ) : EReal) =
        P (t k) + f (t k) := by
    have ht : t k ∈ domP ∩ domφ := by
      cases k with
      | zero => exact ht0
      | succ j => exact htS j
    exact eRealFiniteObjective_coe P f hPNoBot hfNoBot (t k)
      ⟨ht.1, hφf ht.2⟩
  have hcast := (continuous_coe_real_ereal.tendsto
    (sInf ((fun z => Preal z + freal z) ''
      ((domP ∩ domf) ∩ closure domφ)))).comp hreal
  have hstarEq :
      ((sInf ((fun z => Preal z + freal z) ''
        ((domP ∩ domf) ∩ closure domφ)) : ℝ) : EReal) =
        sInf ((fun z => P z + f z) '' Q) := by
    rw [hQ]
    exact hFstar.symm
  simpa only [Function.comp_def, hvalue, hstarEq] using hcast

end FullRelative
