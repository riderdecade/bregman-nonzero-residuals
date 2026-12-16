import BregmanResidual.FullRelativeIterates
/-! A finite-tail telescoping certificate yields summability and vanishing
one-step errors. This is the scalar part needed before Assumption B4. -/

namespace FullRelative

theorem summable_of_eventual_descent
    (s d : ℕ → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hs : ∀ k, 0 ≤ s k) (hd : ∀ k, 0 ≤ d k)
    (m : ℕ)
    (hstep : ∀ k, m ≤ k → s k ≤ lam * (d k - d (k + 1))) :
    Summable s := by
  have htail (n : ℕ) (hmn : m ≤ n) :
      ∑ k ∈ Finset.Ico m n, s k ≤ lam * d m := by
    have hsum := Finset.sum_le_sum (s := Finset.Ico m n)
      (fun k hk => hstep k (Finset.mem_Ico.mp hk).1)
    have htel : (∑ k ∈ Finset.Ico m n, (d k - d (k + 1))) =
        d m - d n := by
      calc
        _ = -∑ k ∈ Finset.Ico m n, (d (k + 1) - d k) := by
          rw [← Finset.sum_neg_distrib]
          congr 1
          ext k
          ring
        _ = -(d n - d m) := by rw [Finset.sum_Ico_sub d hmn]
        _ = d m - d n := by ring
    rw [← Finset.mul_sum, htel] at hsum
    nlinarith [mul_nonneg hlam (hd n)]
  apply summable_of_sum_range_le hs
    (c := (∑ k ∈ Finset.range m, s k) + max (lam * d m) 0)
  intro n
  by_cases hmn : m ≤ n
  · have hsplit := Finset.sum_range_add_sum_Ico s hmn
    have hbound := htail n hmn
    have hmax : lam * d m ≤ max (lam * d m) 0 := le_max_left _ _
    linarith
  · have hnm : n ≤ m := Nat.le_of_not_ge hmn
    have hsplit := Finset.sum_range_add_sum_Ico s hnm
    have htail_nonneg : 0 ≤ ∑ k ∈ Finset.Ico n m, s k :=
      Finset.sum_nonneg (fun k hk => hs k)
    have hmax : 0 ≤ max (lam * d m) 0 := le_max_right _ _
    linarith

theorem eventual_descent_step_tendsto_zero
    (s d : ℕ → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hs : ∀ k, 0 ≤ s k) (hd : ∀ k, 0 ≤ d k)
    (m : ℕ)
    (hstep : ∀ k, m ≤ k → s k ≤ lam * (d k - d (k + 1))) :
    Filter.Tendsto s Filter.atTop (nhds (0 : ℝ)) :=
  (summable_of_eventual_descent s d lam hlam hs hd m hstep).tendsto_atTop_zero

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem algorithm1_source_step_bregman_tendsto_zero_of_optimum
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
      (fun k => bregman φ gradφ (t (k + 1)) (x k))
      Filter.atTop (nhds (0 : ℝ)) := by
  obtain ⟨m, hm⟩ := source_growing_radius_eventually_contains t w
  let c : ℝ := lam - L - lam * σ
  let D : ℕ → ℝ := fun k => bregman φ gradφ (t (k + 1)) (x k)
  let d : ℕ → ℝ := fun k => bregman φ gradφ w (x k)
  have hD (k : ℕ) : 0 ≤ D k := by
    unfold D bregman
    have hsupport := convex_support_of_hasFDerivAt hφConvex
      (interior_subset (hxXI k).2) (htS k).2
      (hφGrad (x k) (hxXI k).2)
    linarith
  have hd (k : ℕ) : 0 ≤ d k := by
    unfold d bregman
    have hsupport := convex_support_of_hasFDerivAt hφConvex
      (interior_subset (hxXI k).2) hw.2
      (hφGrad (x k) (hxXI k).2)
    linarith
  have hstep (k : ℕ) (hmk : m ≤ k) :
      c * D k ≤ lam * (d k - d (k + 1)) := by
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
    have hgap : P w + f w ≤ P (t (k + 1)) + f (t (k + 1)) := by
      rw [hwopt]
      exact csInf_le hbelow
        ⟨t (k + 1), ⟨⟨(htS k).1, hφf (htS k).2⟩,
          subset_closure (htS k).2⟩, rfl⟩
    dsimp [c, D, d]
    linarith
  have hscaled : Filter.Tendsto (fun k => c * D k)
      Filter.atTop (nhds (0 : ℝ)) :=
    eventual_descent_step_tendsto_zero
      (fun k => c * D k) d lam hlam.le
      (fun k => mul_nonneg hc.le (hD k)) hd m hstep
  have hdiv := hscaled.div_const c
  have hcne : c ≠ 0 := ne_of_gt hc
  simpa [c, D, hcne] using hdiv

end FullRelative
