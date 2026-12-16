import BregmanResidual.FullRelativeAveraged
import BregmanResidual.FullRelativeTailSummable
set_option maxHeartbeats 1000000

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem scalar_average_rate_of_summable
    (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (hsum : Summable a)
    (b : ℕ → ℝ)
    (hbound : ∀ n, b n ≤
      (Finset.sum (Finset.Ico 0 (n + 1)) a) / (n + 1 : ℕ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, b n ≤ C / (n + 1 : ℕ) := by
  refine ⟨∑' k : ℕ, a k, tsum_nonneg ha, ?_⟩
  intro n
  have hsumBound := hsum.sum_le_tsum (Finset.Ico 0 (n + 1))
    (fun k _ => ha k)
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  exact (hbound n).trans
    (div_le_div_of_nonneg_right hsumBound hn.le)

/-- The original feasible average has an attained-optimum O(1/n)
objective gap under the two-point relative rule. The growing-radius
test only yields the comparator estimate after a comparator-dependent
finite index; the constant absorbs that prefix. -/
theorem algorithm1_source_averaged_attained_rate
    (domP domφ domf X : Set E)
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (x t g Δ : ℕ → E) (δ : ℕ → ℝ)
    (lam L σ : ℝ) (hlam : 0 < lam)
    (hσ : 0 < σ) (hσbound : σ < (lam - L) / lam)
    (hφf : domφ ⊆ domf)
    (hPConvex : ConvexOn ℝ domP P)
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
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      P (sourceAverage t n) + f (sourceAverage t n) -
        sInf ((fun z => P z + f z) ''
          ((domP ∩ domf) ∩ closure domφ)) ≤
        C / (n + 1 : ℕ) := by
  let F : E → ℝ := fun z => P z + f z
  let Fstar : ℝ := sInf (F '' ((domP ∩ domf) ∩ closure domφ))
  let c : ℝ := lam - L - lam * σ
  let gap : ℕ → ℝ := fun k => F (t (k + 1)) - Fstar
  let s : ℕ → ℝ := fun k => c * bregman φ gradφ (t (k + 1)) (x k)
  let d : ℕ → ℝ := fun k => bregman φ gradφ w (x k)
  have hc : 0 < c := by
    dsimp [c]
    have hh := (lt_div_iff₀ hlam).mp hσbound
    nlinarith
  have hgap (k : ℕ) : 0 ≤ gap k := by
    have hlow := csInf_le hbelow
      ⟨t (k + 1), ⟨⟨(htS k).1, hφf (htS k).2⟩,
        subset_closure (htS k).2⟩, rfl⟩
    exact sub_nonneg.mpr hlow
  have hs (k : ℕ) : 0 ≤ s k := by
    have hsupport := convex_support_of_hasFDerivAt hφConvex
      (interior_subset (hxXI k).2) (htS k).2
      (hφGrad (x k) (hxXI k).2)
    dsimp [s, bregman]
    exact mul_nonneg hc.le (by linarith)
  have hd (k : ℕ) : 0 ≤ d k := by
    have hsupport := convex_support_of_hasFDerivAt hφConvex
      (interior_subset (hxXI k).2) hw.2
      (hφGrad (x k) (hxXI k).2)
    dsimp [d, bregman]
    linarith
  obtain ⟨m, hm⟩ := source_growing_radius_eventually_contains t w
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
    dsimp [gap, s, c, d, F, Fstar]
    rw [← hwopt]
    exact hbase
  have hsum : Summable (fun k => gap k + s k) :=
    summable_of_eventual_descent (fun k => gap k + s k) d lam
      hlam.le (fun k => add_nonneg (hgap k) (hs k)) hd m hstep
  have hsumGap : Summable gap :=
    Summable.of_nonneg_of_le hgap
      (fun k => le_add_of_nonneg_right (hs k)) hsum
  have hF : ConvexOn ℝ (domP ∩ domf) F := by
    refine ⟨hPConvex.1.inter hfConvex.1, ?_⟩
    intro a ha b hb p q hp hq hpq
    have hPa := hPConvex.2 ha.1 hb.1 hp hq hpq
    have hfa := hfConvex.2 ha.2 hb.2 hp hq hpq
    simp only [smul_eq_mul] at hPa hfa ⊢
    dsimp [F]
    linarith
  have hJ : ∀ n,
      F (sourceAverage t n) ≤
        Finset.sum (Finset.Ico 0 (n + 1))
          (fun k => ((n + 1 : ℕ) : ℝ)⁻¹ * F (t (k + 1))) := by
    intro n
    exact sourceAverage_objective_le_mean domP domφ domf P f
      hφf hF t htS n
  have hbound (n : ℕ) :
      F (sourceAverage t n) - Fstar ≤
        (Finset.sum (Finset.Ico 0 (n + 1)) gap) /
          (n + 1 : ℕ) := by
    have htotal := sourceAverage_gap_le_total F Fstar 0 t
      (fun _ => 0) hJ (le_refl 0)
      (fun _ => le_refl 0) n
    simpa only [gap, zero_mul, add_zero] using htotal
  exact scalar_average_rate_of_summable gap hgap hsumGap
    (fun n => F (sourceAverage t n) - Fstar) hbound

end FullRelative
