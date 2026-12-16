import BregmanResidual.FullRelativeWeightedLast
namespace FullRelative

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The weighted discrepancy alternative in source Theorem 3.2(iii),
with the original two-point inclusion and growing-radius rule. -/
theorem algorithm1_source_last_objective_of_weighted_discrepancy
    (domP domφ domf X : Set E)
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (x t g Δ : ℕ → E) (δ : ℕ → ℝ)
    (lam L σ : ℝ) (hlam : 0 < lam)
    (hσ : 0 < σ) (hσbound : σ < (lam - L) / lam)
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
          σ * bregman φ gradφ (t (k + 1)) (x k))
    (hweighted : Tendsto
      (fun n : ℕ => Finset.sum (Finset.Ico 0 (n + 1))
        (fun k => (k : ℝ) *
          bregman φ gradφ (t (k + 1)) (x (k + 1))) /
            (n + 1 : ℕ)) atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun k => P (t k) + f (t k)) atTop
      (𝓝 (sInf ((fun z => P z + f z) ''
        ((domP ∩ domf) ∩ closure domφ)))) := by
  let F : E → ℝ := fun z => P z + f z
  let Fstar : ℝ := sInf (F '' ((domP ∩ domf) ∩ closure domφ))
  let c : ℝ := lam - L - lam * σ
  let S : ℕ → ℝ := fun k => bregman φ gradφ (t (k + 1)) (x k)
  let J : ℕ → ℝ := fun k => bregman φ gradφ (t (k + 1)) (x (k + 1))
  let a : ℕ → ℝ := fun k => F (t (k + 1)) - Fstar
  let A : ℕ → ℝ := fun k => a k + lam * J k
  have hc : 0 < c := by
    dsimp [c]
    have hh := (lt_div_iff₀ hlam).mp hσbound
    nlinarith
  have hD {z b : E} (hz : z ∈ domφ) (hb : b ∈ interior domφ) :
      0 ≤ bregman φ gradφ z b := by
    unfold bregman
    have hs := convex_support_of_hasFDerivAt hφConvex
      (interior_subset hb) hz (hφGrad b hb)
    linarith
  have hS (k : ℕ) : 0 ≤ S k := hD (htS k).2 (hxXI k).2
  have hJ (k : ℕ) : 0 ≤ J k := hD (htS k).2 (hxXI (k + 1)).2
  have ha (k : ℕ) : 0 ≤ a k := by
    dsimp [a, Fstar, F]
    have hh := csInf_le hbelow
      ⟨t (k + 1), ⟨⟨(htS k).1, hφf (htS k).2⟩,
        subset_closure (htS k).2⟩, rfl⟩
    linarith
  have hcontrol (k : ℕ) : J k ≤ σ * S k := by
    have hδdiv : 0 ≤ δ k / lam :=
      div_nonneg (hcert k).1 hlam.le
    have hR : 0 ≤ ‖t (k + 1)‖ + max ((k : ℝ) + 1) ‖t k‖ := by
      have hh : 0 ≤ max ((k : ℝ) + 1) ‖t k‖ :=
        le_trans (norm_nonneg _) (le_max_right _ _)
      positivity
    have hres : 0 ≤
        (‖t (k + 1)‖ + max ((k : ℝ) + 1) ‖t k‖) * ‖Δ k‖ / lam :=
      div_nonneg (mul_nonneg hR (norm_nonneg _)) hlam.le
    dsimp [J, S]
    linarith [hstop k]
  have hmean := algorithm1_source_average_error_vanishes_of_convex_derivatives
    domP domφ domf X P f φ gradf gradφ x t g Δ δ
    lam L σ hlam hc.le hP hφ hφf hPConvex hfConvex hφConvex
    hfGrad hφGrad hSX v hvP hvI hbelow hxXI htS hcert
    hsmooth hinclude hstop
  have hmeanA : Tendsto
      (fun n : ℕ => Finset.sum (Finset.Ico 0 (n + 1)) A /
        (n + 1 : ℕ)) atTop (𝓝 (0 : ℝ)) :=
    energy_mean_zero_of_stop a S J c lam σ hc hlam.le hσ.le
      ha hS hJ hcontrol hmean
  have hquasi (k : ℕ) : A (k + 1) ≤ A k + lam * J (k + 1) := by
    have hsub := delta_subgradient_comparator
      (hcert (k + 1)) (htS k).1
    have hf := convex_support_of_hasFDerivAt hfConvex
      (hφf (interior_subset (hxXI (k + 1)).2))
      (hφf (htS k).2) (hfGrad (x (k + 1)) (hxXI (k + 1)).2)
    have hsm := restricted_smoothness_at_step hsmooth
      (hxXI (k + 1)) ⟨hSX (htS (k + 1)), (htS (k + 1)).2⟩
    have hbase := twoPoint_descent P f φ gradf gradφ
      (x (k + 1)) (x (k + 2)) (t (k + 2)) (t (k + 1))
      (g (k + 1)) (Δ (k + 1)) (δ (k + 1)) L lam σ
      (max (((k + 1 : ℕ) : ℝ) + 1) ‖t (k + 1)‖)
      hlam (le_max_right _ _) hsub hf hsm
      (hinclude (k + 1)) (hstop (k + 1))
    have hterminal : 0 ≤
        bregman φ gradφ (t (k + 1)) (x (k + 2)) :=
      hD (htS k).2 (hxXI (k + 2)).2
    dsimp [A, a, J, S, F, Fstar]
    nlinarith [mul_nonneg hlam.le hterminal,
      mul_nonneg hc.le (hS (k + 1))]
  have hA (k : ℕ) : 0 ≤ A k :=
    add_nonneg (ha k) (mul_nonneg hlam.le (hJ k))
  have hAtend : Tendsto A atTop (𝓝 (0 : ℝ)) :=
    quasi_antitone_last_tendsto_of_weighted_mean A J lam hA
      hquasi hmeanA hweighted
  have hatend : Tendsto a atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero ha (fun k => le_add_of_nonneg_right
      (mul_nonneg hlam.le (hJ k))) hAtend
  have hshift := hatend.add_const Fstar
  have hshift' : Tendsto (fun k => F (t (k + 1))) atTop (𝓝 Fstar) := by
    simpa only [sub_add_cancel, zero_add, a] using hshift
  exact last_objective_tendsto_of_shift F t Fstar hshift'

end FullRelative
