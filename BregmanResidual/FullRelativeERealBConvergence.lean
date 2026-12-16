import BregmanResidual.FullRelativeERealOptimum
import BregmanResidual.FullRelativeClosedObjective
/-! Original extended-real Algorithm 1 two-sequence convergence under
Assumption B and bounded reported points. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem algorithm1_eReal_two_sequences_converge_of_B
    (P f φ : E → EReal) (Q X : Set E)
    (gradf gradφ : E → E)
    (x t g Δ : ℕ → E) (δ : ℕ → ℝ)
    (lam L σ : ℝ) (hlam : 0 < lam)
    (hc : 0 < lam - L - lam * σ)
    (hPNoBot : ∀ v, P v ≠ ⊥)
    (hfNoBot : ∀ v, f v ≠ ⊥)
    (hφNoBot : ∀ v, φ v ≠ ⊥)
    (hPClosed : LowerSemicontinuous P)
    (hfClosed : LowerSemicontinuous f)
    (hfConvex : ERealEpigraphConvex f)
    (hφConvex : ERealEpigraphConvex φ)
    (hφf : eRealFiniteDomain φ ⊆ eRealFiniteDomain f)
    (hQ : Q = closure (eRealFiniteDomain φ))
    (hSX : eRealFiniteDomain P ∩ eRealFiniteDomain φ ⊆ X)
    (hA4 : (⊥ : EReal) < sInf ((fun v => P v + f v) '' Q))
    (hfGrad : ∀ a ∈ interior (eRealFiniteDomain φ),
      HasFDerivAt (eRealFiniteValue f) (innerSL ℝ (gradf a)) a)
    (hφGrad : ∀ a ∈ interior (eRealFiniteDomain φ),
      HasFDerivAt (eRealFiniteValue φ) (innerSL ℝ (gradφ a)) a)
    (hxXI : ∀ k, x k ∈ X ∩ interior (eRealFiniteDomain φ))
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
    (hB1 : IsClosed (eRealFiniteDomain φ))
    (hB2 : ∀ v ∈ eRealFiniteDomain φ, ∀ a : ℝ,
      Bornology.IsBounded
        {y : E | y ∈ interior (eRealFiniteDomain φ) ∧
          bregman (eRealFiniteValue φ) gradφ v y ≤ a})
    (hB3 : SourceB3 (eRealFiniteDomain φ)
      (eRealFiniteValue φ) gradφ)
    (hB4 : SourceB4 (eRealFiniteDomain φ)
      (eRealFiniteValue φ) gradφ)
    (htBound : Bornology.IsBounded (Set.range t))
    (w : E) (hwQ : w ∈
      (eRealFiniteDomain P ∩ eRealFiniteDomain f) ∩ Q)
    (hwopt : P w + f w = sInf ((fun v => P v + f v) '' Q)) :
    ∃ z : E, z ∈ eRealFiniteDomain P ∩ eRealFiniteDomain φ ∧
      P z + f z = sInf ((fun v => P v + f v) '' Q) ∧
      Filter.Tendsto x Filter.atTop (nhds z) ∧
      Filter.Tendsto t Filter.atTop (nhds z) := by
  let domP := eRealFiniteDomain P
  let domf := eRealFiniteDomain f
  let domφ := eRealFiniteDomain φ
  let Preal := eRealFiniteValue P
  let freal := eRealFiniteValue f
  let φreal := eRealFiniteValue φ
  have hfc : ConvexOn ℝ domf freal :=
    eRealEpigraphConvex_finite_rep f hfNoBot hfConvex
  have hφc : ConvexOn ℝ domφ φreal :=
    eRealEpigraphConvex_finite_rep φ hφNoBot hφConvex
  have hA4' : (⊥ : EReal) <
      sInf ((fun v => P v + f v) '' closure domφ) := by
    simpa only [hQ] using hA4
  have hwQ' : w ∈ (domP ∩ domf) ∩ closure domφ := by
    simpa only [hQ] using hwQ
  have hNonempty :
      (closure domφ ∩ (domP ∩ domf)).Nonempty :=
    ⟨w, hwQ'.2, hwQ'.1⟩
  have hFstar := eReal_source_inf_Q_eq_finite_of_A4
    P f hPNoBot hfNoBot (closure domφ) hNonempty hA4'
  have hBound := eReal_source_lower_bound_of_inf_gt_bot
    (fun v => P v + f v) (closure domφ) hA4'
  have hbelow : BddBelow
      ((fun v => Preal v + freal v) ''
        ((domP ∩ domf) ∩ closure domφ)) := by
    obtain ⟨b, hb⟩ := hBound
    refine ⟨b, ?_⟩
    rintro v ⟨y, hy, rfl⟩
    have heq := eRealFiniteObjective_coe P f hPNoBot hfNoBot y hy.1
    have hh := hb y hy.2
    rw [← heq] at hh
    exact EReal.coe_le_coe_iff.mp hh
  have hset :
      (closure domφ ∩ (domP ∩ domf)) =
        ((domP ∩ domf) ∩ closure domφ) := Set.inter_comm _ _
  rw [hset] at hFstar
  have hwoptReal : Preal w + freal w =
      sInf ((fun v => Preal v + freal v) ''
        ((domP ∩ domf) ∩ closure domφ)) := by
    have h := (eReal_optimum_iff_finite_representative
      P f (closure domφ) hPNoBot hfNoBot hNonempty hA4'
      w ⟨hwQ'.2, hwQ'.1⟩).mp
      (by simpa only [hQ] using hwopt)
    change Preal w + freal w =
      sInf ((fun v => Preal v + freal v) ''
        (closure domφ ∩ (domP ∩ domf))) at h
    rw [hset] at h
    exact h
  have hresult := algorithm1_source_two_sequences_converge_of_closed_summands
    domP domφ domf X Preal freal φreal gradf gradφ
    x t g Δ δ lam L σ hlam hc hφf hfc hφc
    hfGrad hφGrad hSX hbelow hxXI htS hcert hsmooth
    hinclude hstop hB1 hB2 hB3 hB4
    (eRealFiniteValue_lsc P hPNoBot hPClosed)
    (eRealFiniteValue_lsc f hfNoBot hfClosed)
    htBound w hwQ' hwoptReal
  obtain ⟨z, hz, hzopt, hxconv, htconv⟩ := hresult
  refine ⟨z, hz, ?_, hxconv, htconv⟩
  have hvalue := eRealFiniteObjective_coe P f hPNoBot hfNoBot z
    ⟨hz.1, hφf hz.2⟩
  have hstarEq :
      ((sInf ((fun v => Preal v + freal v) ''
        ((domP ∩ domf) ∩ closure domφ)) : ℝ) : EReal) =
        sInf ((fun v => P v + f v) '' Q) := by
    rw [hQ]
    exact hFstar.symm
  calc
    P z + f z = ((Preal z + freal z : ℝ) : EReal) := hvalue.symm
    _ = _ := congrArg (fun r : ℝ => (r : EReal)) hzopt
    _ = sInf ((fun v => P v + f v) '' Q) := hstarEq

end FullRelative
