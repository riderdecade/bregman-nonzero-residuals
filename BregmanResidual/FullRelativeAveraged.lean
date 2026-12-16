import BregmanResidual.FullRelativeConvexSupport
import Mathlib.Analysis.Convex.Jensen

/-! Jensen's finite-iterate bridge for the actual Algorithm 1 feasible outputs. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def sourceAverage (t : ℕ → E) (n : ℕ) : E :=
  ∑ k ∈ Finset.Ico 0 (n + 1), ((n + 1 : ℕ) : ℝ)⁻¹ • t (k + 1)

private theorem source_weights_sum (n : ℕ) :
    ∑ _k ∈ Finset.Ico 0 (n + 1), ((n + 1 : ℕ) : ℝ)⁻¹ = 1 := by
  simp only [Finset.sum_const, Nat.card_Ico]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  simp [hn]

theorem sourceAverage_mem
    (domP domφ : Set E) (hP : Convex ℝ domP)
    (hφ : Convex ℝ domφ) (t : ℕ → E)
    (ht : ∀ k, t (k + 1) ∈ domP ∩ domφ) (n : ℕ) :
    sourceAverage t n ∈ domP ∩ domφ := by
  unfold sourceAverage
  exact (hP.inter hφ).sum_mem
    (by intro i hi; positivity) (source_weights_sum n)
    (by intro i hi; exact ht i)

theorem sourceAverage_objective_le_mean
    (domP domφ domf : Set E) (P f : E → ℝ)
    (hφf : domφ ⊆ domf)
    (hF : ConvexOn ℝ (domP ∩ domf) (fun z => P z + f z))
    (t : ℕ → E) (ht : ∀ k, t (k + 1) ∈ domP ∩ domφ)
    (n : ℕ) :
    P (sourceAverage t n) + f (sourceAverage t n) ≤
      ∑ k ∈ Finset.Ico 0 (n + 1),
        ((n + 1 : ℕ) : ℝ)⁻¹ * (P (t (k + 1)) + f (t (k + 1))) := by
  have h := hF.map_sum_le
    (t := Finset.Ico 0 (n + 1))
    (w := fun _k => ((n + 1 : ℕ) : ℝ)⁻¹)
    (p := fun k => t (k + 1))
    (by intro i hi; positivity)
    (source_weights_sum n)
    (by intro i hi; exact ⟨(ht i).1, hφf (ht i).2⟩)
  simpa only [sourceAverage, smul_eq_mul] using h

theorem sourceAverage_gap_le_total
    (F : E → ℝ) (Fstar c : ℝ)
    (t : ℕ → E) (D : ℕ → ℝ)
    (hJ : ∀ n, F (sourceAverage t n) ≤
      ∑ k ∈ Finset.Ico 0 (n + 1),
        ((n + 1 : ℕ) : ℝ)⁻¹ * F (t (k + 1)))
    (hc : 0 ≤ c) (hD : ∀ k, 0 ≤ D k) (n : ℕ) :
    F (sourceAverage t n) - Fstar ≤
      (Finset.sum (Finset.Ico 0 (n + 1))
        (fun k => (F (t (k + 1)) - Fstar) + c * D k)) /
          (n + 1 : ℕ) := by
  let N : ℝ := (n + 1 : ℕ)
  have hweights : ∑ _k ∈ Finset.Ico 0 (n + 1), N⁻¹ = 1 :=
    source_weights_sum n
  have hJ' : F (sourceAverage t n) - Fstar ≤
      ∑ k ∈ Finset.Ico 0 (n + 1), N⁻¹ *
        (F (t (k + 1)) - Fstar) := by
    have h := hJ n
    change F (sourceAverage t n) ≤
      ∑ k ∈ Finset.Ico 0 (n + 1), N⁻¹ * F (t (k + 1)) at h
    calc
      F (sourceAverage t n) - Fstar ≤
          (∑ k ∈ Finset.Ico 0 (n + 1), N⁻¹ * F (t (k + 1))) -
            (∑ _k ∈ Finset.Ico 0 (n + 1), N⁻¹) * Fstar := by
              rw [hweights]; linarith
      _ = ∑ k ∈ Finset.Ico 0 (n + 1), N⁻¹ *
          (F (t (k + 1)) - Fstar) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            congr 1
            ext k
            ring
  have hsum :
      (∑ k ∈ Finset.Ico 0 (n + 1), N⁻¹ *
          (F (t (k + 1)) - Fstar)) ≤
      ∑ k ∈ Finset.Ico 0 (n + 1), N⁻¹ *
          ((F (t (k + 1)) - Fstar) + c * D k) := by
    apply Finset.sum_le_sum
    intro k hk
    have hN : 0 ≤ N⁻¹ := by positivity
    nlinarith [mul_nonneg hc (hD k)]
  calc
    F (sourceAverage t n) - Fstar ≤
      ∑ k ∈ Finset.Ico 0 (n + 1), N⁻¹ *
        (F (t (k + 1)) - Fstar) := hJ'
    _ ≤ ∑ k ∈ Finset.Ico 0 (n + 1), N⁻¹ *
        ((F (t (k + 1)) - Fstar) + c * D k) := hsum
    _ = (Finset.sum (Finset.Ico 0 (n + 1))
          (fun k => (F (t (k + 1)) - Fstar) + c * D k)) /
            (n + 1 : ℕ) := by
      rw [← Finset.mul_sum, div_eq_mul_inv]
      ring

theorem sourceAverage_objective_tendsto_of_total
    (F : E → ℝ) (Fstar c : ℝ)
    (t : ℕ → E) (D : ℕ → ℝ)
    (hlower : ∀ n, Fstar ≤ F (sourceAverage t n))
    (hJ : ∀ n, F (sourceAverage t n) ≤
      ∑ k ∈ Finset.Ico 0 (n + 1),
        ((n + 1 : ℕ) : ℝ)⁻¹ * F (t (k + 1)))
    (hc : 0 ≤ c) (hD : ∀ k, 0 ≤ D k)
    (hmean : Filter.Tendsto
      (fun n => (Finset.sum (Finset.Ico 0 (n + 1))
        (fun k => (F (t (k + 1)) - Fstar) + c * D k)) /
          (n + 1 : ℕ)) Filter.atTop (nhds (0 : ℝ))) :
    Filter.Tendsto (fun n => F (sourceAverage t n))
      Filter.atTop (nhds Fstar) := by
  have hgap : Filter.Tendsto
      (fun n => F (sourceAverage t n) - Fstar)
      Filter.atTop (nhds (0 : ℝ)) :=
    squeeze_zero
      (fun n => sub_nonneg.mpr (hlower n))
      (fun n => sourceAverage_gap_le_total F Fstar c t D hJ hc hD n)
      hmean
  have h := hgap.add_const Fstar
  simpa only [sub_add_cancel, zero_add] using h

theorem algorithm1_source_averaged_objective_tendsto
    (domP domφ domf X : Set E)
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (x t g Δ : ℕ → E) (δ : ℕ → ℝ)
    (lam L σ : ℝ) (hlam : 0 < lam)
    (hc : 0 ≤ lam - L - lam * σ)
    (hP : Convex ℝ domP) (hφ : Convex ℝ domφ)
    (hφf : domφ ⊆ domf)
    (hPConvex : ConvexOn ℝ domP P)
    (hfConvex : ConvexOn ℝ domf f)
    (hφConvex : ConvexOn ℝ domφ φ)
    (hfGrad : ∀ a ∈ interior domφ,
      HasFDerivAt f (innerSL ℝ (gradf a)) a)
    (hφGrad : ∀ a ∈ interior domφ,
      HasFDerivAt φ (innerSL ℝ (gradφ a)) a)
    (hSX : domP ∩ domφ ⊆ X)
    (v : E) (hvP : v ∈ domP) (hvI : v ∈ interior domφ)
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
          σ * bregman φ gradφ (t (k + 1)) (x k)) :
    Filter.Tendsto
      (fun n => P (sourceAverage t n) + f (sourceAverage t n))
      Filter.atTop
      (nhds (sInf ((fun z => P z + f z) ''
        ((domP ∩ domf) ∩ closure domφ)))) := by
  let F : E → ℝ := fun z => P z + f z
  let Fstar : ℝ := sInf (F '' ((domP ∩ domf) ∩ closure domφ))
  let c : ℝ := lam - L - lam * σ
  let D : ℕ → ℝ := fun k => bregman φ gradφ (t (k + 1)) (x k)
  have hPF : Convex ℝ (domP ∩ domf) := hP.inter hfConvex.1
  have hF : ConvexOn ℝ (domP ∩ domf) F := by
    refine ⟨hPF, ?_⟩
    intro a ha b hb p q hp hq hpq
    have hPineq := hPConvex.2 ha.1 hb.1 hp hq hpq
    have hfineq := hfConvex.2 ha.2 hb.2 hp hq hpq
    simp only [smul_eq_mul] at *
    dsimp [F]
    linarith
  have havgmem (n : ℕ) : sourceAverage t n ∈ domP ∩ domφ :=
    sourceAverage_mem domP domφ hP hφ t htS n
  have hlower (n : ℕ) : Fstar ≤ F (sourceAverage t n) := by
    exact csInf_le hbelow
      ⟨sourceAverage t n,
        ⟨⟨(havgmem n).1, hφf (havgmem n).2⟩,
          subset_closure (havgmem n).2⟩, rfl⟩
  have hJ (n : ℕ) : F (sourceAverage t n) ≤
      ∑ k ∈ Finset.Ico 0 (n + 1),
        ((n + 1 : ℕ) : ℝ)⁻¹ * F (t (k + 1)) :=
    sourceAverage_objective_le_mean domP domφ domf P f
      hφf hF t htS n
  have hD (k : ℕ) : 0 ≤ D k := by
    unfold D bregman
    have hs := convex_support_of_hasFDerivAt hφConvex
      (interior_subset (hxXI k).2) (htS k).2
      (hφGrad (x k) (hxXI k).2)
    linarith
  have hmean : Filter.Tendsto
      (fun n => (Finset.sum (Finset.Ico 0 (n + 1))
        (fun k => (F (t (k + 1)) - Fstar) + c * D k)) /
          (n + 1 : ℕ)) Filter.atTop (nhds (0 : ℝ)) := by
    exact algorithm1_source_average_error_vanishes_of_convex_derivatives
      domP domφ domf X P f φ gradf gradφ x t g Δ δ
      lam L σ hlam hc hP hφ hφf hPConvex hfConvex hφConvex
      hfGrad hφGrad hSX v hvP hvI hbelow hxXI htS hcert
      hsmooth hinclude hstop
  exact sourceAverage_objective_tendsto_of_total F Fstar c t D
    hlower hJ hc hD hmean

end FullRelative
