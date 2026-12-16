import BregmanResidual.FullRelativeTailSummable
/-! Under an attained optimum, the source comparator tail bound makes
Algorithm 1 objective gaps summable for the full strict relative range. -/

namespace FullRelative

theorem eventual_descent_gap_tendsto_zero
    (gap s d : ℕ → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hgap : ∀ k, 0 ≤ gap k) (hs : ∀ k, 0 ≤ s k)
    (hd : ∀ k, 0 ≤ d k) (m : ℕ)
    (hstep : ∀ k, m ≤ k →
      gap k + s k ≤ lam * (d k - d (k + 1))) :
    Filter.Tendsto gap Filter.atTop (nhds (0 : ℝ)) := by
  have hsum : Summable (fun k => gap k + s k) :=
    summable_of_eventual_descent (fun k => gap k + s k) d lam
      hlam (fun k => add_nonneg (hgap k) (hs k)) hd m hstep
  exact squeeze_zero hgap
    (fun k => le_add_of_nonneg_right (hs k))
    hsum.tendsto_atTop_zero

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem algorithm1_source_last_objective_tendsto_of_optimum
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
    (w : E) (hw : w ∈ domP ∩ domφ)
    (hwopt : P w + f w =
      sInf ((fun z => P z + f z) ''
        ((domP ∩ domf) ∩ closure domφ))) :
    Filter.Tendsto
      (fun k => P (t (k + 1)) + f (t (k + 1)))
      Filter.atTop
      (nhds (sInf ((fun z => P z + f z) ''
        ((domP ∩ domf) ∩ closure domφ)))) := by
  obtain ⟨m, hm⟩ := source_growing_radius_eventually_contains t w
  let Fstar : ℝ := sInf ((fun z => P z + f z) ''
    ((domP ∩ domf) ∩ closure domφ))
  let c : ℝ := lam - L - lam * σ
  let gap : ℕ → ℝ := fun k => P (t (k + 1)) + f (t (k + 1)) - Fstar
  let s : ℕ → ℝ := fun k => c * bregman φ gradφ (t (k + 1)) (x k)
  let d : ℕ → ℝ := fun k => bregman φ gradφ w (x k)
  have hgap (k : ℕ) : 0 ≤ gap k := by
    have hlow := csInf_le hbelow
      ⟨t (k + 1), ⟨⟨(htS k).1, hφf (htS k).2⟩,
        subset_closure (htS k).2⟩, rfl⟩
    exact sub_nonneg.mpr hlow
  have hs (k : ℕ) : 0 ≤ s k := by
    have hsupport := convex_support_of_hasFDerivAt hφConvex
      (interior_subset (hxXI k).2) (htS k).2
      (hφGrad (x k) (hxXI k).2)
    dsimp [s, c, bregman]
    exact mul_nonneg hc.le (by linarith)
  have hd (k : ℕ) : 0 ≤ d k := by
    have hsupport := convex_support_of_hasFDerivAt hφConvex
      (interior_subset (hxXI k).2) hw.2
      (hφGrad (x k) (hxXI k).2)
    dsimp [d, bregman]
    linarith
  have hstep (k : ℕ) (hmk : m ≤ k) :
      gap k + s k ≤ lam * (d k - d (k + 1)) := by
    have hsub := delta_subgradient_comparator (hcert k) hw.1
    have hf := convex_support_of_hasFDerivAt hfConvex
      (hφf (interior_subset (hxXI k).2)) (hφf hw.2)
      (hfGrad (x k) (hxXI k).2)
    have hsm := restricted_smoothness_at_step hsmooth
      (hxXI k) ⟨hSX (htS k), (htS k).2⟩
    have hbase := twoPoint_descent P f φ gradf gradφ
      (x k) (x (k + 1)) (t (k + 1)) w
      (g k) (Δ k) (δ k) L lam σ
      (max ((k : ℝ) + 1) ‖t k‖)
      hlam (hm k hmk) hsub hf hsm (hinclude k) (hstop k)
    dsimp [gap, s, c, d, Fstar]
    rw [← hwopt]
    exact hbase
  have hzero := eventual_descent_gap_tendsto_zero gap s d lam
    hlam.le hgap hs hd m hstep
  have h := hzero.add_const Fstar
  simpa only [gap, sub_add_cancel, zero_add] using h

end FullRelative
