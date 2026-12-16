import BregmanResidual.FullRelativeAveraged
/-! Algorithm 1 energy descent and the scalar last-iterate argument. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem algorithm1_stop_gap_control
    (φ : E → ℝ) (gradφ : E → E)
    (x t Δ : ℕ → E) (δ : ℕ → ℝ)
    (lam c σ : ℝ) (hlam : 0 < lam)
    (hcoef : lam * σ ≤ c)
    (k : ℕ) (hδ : 0 ≤ δ k)
    (hs : 0 ≤ bregman φ gradφ (t (k + 1)) (x k))
    (hstop : δ k / lam +
      bregman φ gradφ (t (k + 1)) (x (k + 1)) +
      (‖t (k + 1)‖ + max ((k : ℝ) + 1) ‖t k‖) * ‖Δ k‖ / lam ≤
        σ * bregman φ gradφ (t (k + 1)) (x k)) :
    lam * bregman φ gradφ (t (k + 1)) (x (k + 1)) ≤
      c * bregman φ gradφ (t (k + 1)) (x k) := by
  have hδdiv : 0 ≤ δ k / lam := div_nonneg hδ hlam.le
  have hR : 0 ≤ ‖t (k + 1)‖ + max ((k : ℝ) + 1) ‖t k‖ := by
    have hmax : 0 ≤ max ((k : ℝ) + 1) ‖t k‖ :=
      le_trans (norm_nonneg _) (le_max_right _ _)
    positivity
  have hres : 0 ≤
      (‖t (k + 1)‖ + max ((k : ℝ) + 1) ‖t k‖) * ‖Δ k‖ / lam := by
    exact div_nonneg (mul_nonneg hR (norm_nonneg _)) hlam.le
  have hJ : bregman φ gradφ (t (k + 1)) (x (k + 1)) ≤
      σ * bregman φ gradφ (t (k + 1)) (x k) := by
    linarith
  have hLamJ := mul_le_mul_of_nonneg_left hJ hlam.le
  have hcoefterm : 0 ≤ (c - lam * σ) *
      bregman φ gradφ (t (k + 1)) (x k) :=
    mul_nonneg (sub_nonneg.mpr hcoef) hs
  nlinarith

theorem algorithm1_energy_step_of_descent
    (F φ : E → ℝ) (gradφ : E → E)
    (x t Δ : ℕ → E) (δ : ℕ → ℝ)
    (lam c σ : ℝ) (hlam : 0 < lam)
    (hcoef : lam * σ ≤ c)
    (k : ℕ) (hδ : 0 ≤ δ k)
    (hs : 0 ≤ bregman φ gradφ (t (k + 1)) (x k))
    (hterminal : 0 ≤ bregman φ gradφ (t k) (x (k + 1)))
    (hstep : F (t (k + 1)) - F (t k) +
      c * bregman φ gradφ (t (k + 1)) (x k) ≤
        lam * (bregman φ gradφ (t k) (x k) -
          bregman φ gradφ (t k) (x (k + 1))))
    (hstop : δ k / lam +
      bregman φ gradφ (t (k + 1)) (x (k + 1)) +
      (‖t (k + 1)‖ + max ((k : ℝ) + 1) ‖t k‖) * ‖Δ k‖ / lam ≤
        σ * bregman φ gradφ (t (k + 1)) (x k)) :
    F (t (k + 1)) + lam *
      bregman φ gradφ (t (k + 1)) (x (k + 1)) ≤
        F (t k) + lam * bregman φ gradφ (t k) (x k) := by
  have hδdiv : 0 ≤ δ k / lam := div_nonneg hδ hlam.le
  have hR : 0 ≤ ‖t (k + 1)‖ + max ((k : ℝ) + 1) ‖t k‖ := by
    have hmax : 0 ≤ max ((k : ℝ) + 1) ‖t k‖ :=
      le_trans (norm_nonneg _) (le_max_right _ _)
    positivity
  have hres : 0 ≤
      (‖t (k + 1)‖ + max ((k : ℝ) + 1) ‖t k‖) * ‖Δ k‖ / lam := by
    exact div_nonneg (mul_nonneg hR (norm_nonneg _)) hlam.le
  have hJ : bregman φ gradφ (t (k + 1)) (x (k + 1)) ≤
      σ * bregman φ gradφ (t (k + 1)) (x k) := by
    linarith
  have hLamJ := mul_le_mul_of_nonneg_left hJ hlam.le
  have hcoefterm : 0 ≤ (c - lam * σ) *
      bregman φ gradφ (t (k + 1)) (x k) :=
    mul_nonneg (sub_nonneg.mpr hcoef) hs
  have hterminal' : 0 ≤ lam * bregman φ gradφ (t k) (x (k + 1)) :=
    mul_nonneg hlam.le hterminal
  nlinarith

theorem antitone_nonneg_of_average_zero
    (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (hanti : Antitone a)
    (hmean : Filter.Tendsto
      (fun n => Finset.sum (Finset.Ico 0 (n + 1)) a / (n + 1 : ℕ))
      Filter.atTop (nhds (0 : ℝ))) :
    Filter.Tendsto a Filter.atTop (nhds (0 : ℝ)) := by
  apply squeeze_zero ha ?_ hmean
  intro n
  have hden : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  apply (le_div_iff₀ hden).mpr
  calc
    a n * (n + 1 : ℕ) =
      ∑ _k ∈ Finset.Ico 0 (n + 1), a n := by
        simp [Finset.sum_const, mul_comm]
    _ ≤ ∑ k ∈ Finset.Ico 0 (n + 1), a k := by
      apply Finset.sum_le_sum
      intro k hk
      exact hanti (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2)

theorem last_iterate_gap_vanishes_of_energy
    (a b s : ℕ → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (henergy : Antitone (fun k => a k + b k))
    (hcontrol : ∀ k, b k ≤ s k)
    (hmean : Filter.Tendsto
      (fun n => Finset.sum (Finset.Ico 0 (n + 1))
        (fun k => a k + s k) / (n + 1 : ℕ))
      Filter.atTop (nhds (0 : ℝ))) :
    Filter.Tendsto a Filter.atTop (nhds (0 : ℝ)) := by
  have hmeanE : Filter.Tendsto
      (fun n => Finset.sum (Finset.Ico 0 (n + 1))
        (fun k => a k + b k) / (n + 1 : ℕ))
      Filter.atTop (nhds (0 : ℝ)) := by
    refine squeeze_zero
      (f := fun n => Finset.sum (Finset.Ico 0 (n + 1))
        (fun k => a k + b k) / (n + 1 : ℕ))
      (g := fun n => Finset.sum (Finset.Ico 0 (n + 1))
        (fun k => a k + s k) / (n + 1 : ℕ)) ?_ ?_ hmean
    · intro n
      apply div_nonneg
      · exact Finset.sum_nonneg (fun k hk => add_nonneg (ha k) (hb k))
      · positivity
    · intro n
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum (fun k hk => by
          simpa [add_comm] using add_le_add_left (hcontrol k) (a k)))
        (by positivity)
  have hE := antitone_nonneg_of_average_zero
    (fun k => a k + b k) (fun k => add_nonneg (ha k) (hb k))
    henergy hmeanE
  exact squeeze_zero ha (fun k => le_add_of_nonneg_right (hb k)) hE

theorem algorithm1_source_last_objective_tendsto
    (domP domφ domf X : Set E)
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (x t g Δ : ℕ → E) (δ : ℕ → ℝ)
    (lam L σ : ℝ) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (hcoef : lam * σ ≤ lam - L - lam * σ)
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
    (ht0 : t 0 ∈ domP ∩ domφ)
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
      (fun k => P (t (k + 1)) + f (t (k + 1)))
      Filter.atTop
      (nhds (sInf ((fun z => P z + f z) ''
        ((domP ∩ domf) ∩ closure domφ)))) := by
  let F : E → ℝ := fun z => P z + f z
  let Fstar : ℝ := sInf (F '' ((domP ∩ domf) ∩ closure domφ))
  let c : ℝ := lam - L - lam * σ
  let S : ℕ → ℝ := fun k => bregman φ gradφ (t (k + 1)) (x k)
  let J : ℕ → ℝ := fun k => bregman φ gradφ (t (k + 1)) (x (k + 1))
  have hc : 0 ≤ c := by
    dsimp [c]
    nlinarith [mul_nonneg hlam.le hσ]
  have ht (k : ℕ) : t k ∈ domP ∩ domφ := by
    cases k with
    | zero => exact ht0
    | succ j => exact htS j
  have hD {z b : E} (hz : z ∈ domφ) (hb : b ∈ interior domφ) :
      0 ≤ bregman φ gradφ z b := by
    unfold bregman
    have hs := convex_support_of_hasFDerivAt hφConvex
      (interior_subset hb) hz (hφGrad b hb)
    linarith
  have hgap (k : ℕ) : 0 ≤ F (t (k + 1)) - Fstar := by
    have hlow := csInf_le hbelow
      ⟨t (k + 1), ⟨⟨(htS k).1, hφf (htS k).2⟩,
        subset_closure (htS k).2⟩, rfl⟩
    exact sub_nonneg.mpr hlow
  have hs (k : ℕ) : 0 ≤ S k := hD (htS k).2 (hxXI k).2
  have hJ (k : ℕ) : 0 ≤ J k := hD (htS k).2 (hxXI (k + 1)).2
  have hcontrol (k : ℕ) : lam * J k ≤ c * S k :=
    algorithm1_stop_gap_control φ gradφ x t Δ δ lam c σ
      hlam hcoef k (hcert k).1 (hs k) (hstop k)
  have hstep (k : ℕ) :
      F (t (k + 1)) - F (t k) + c * S k ≤
        lam * (bregman φ gradφ (t k) (x k) -
          bregman φ gradφ (t k) (x (k + 1))) := by
    have hsub := delta_subgradient_comparator (hcert k) (ht k).1
    have hf := convex_support_of_hasFDerivAt hfConvex
      (hφf (interior_subset (hxXI k).2)) (hφf (ht k).2)
      (hfGrad (x k) (hxXI k).2)
    have hsm := restricted_smoothness_at_step hsmooth
      (hxXI k) ⟨hSX (htS k), (htS k).2⟩
    exact twoPoint_descent P f φ gradf gradφ
      (x k) (x (k + 1)) (t (k + 1)) (t k)
      (g k) (Δ k) (δ k) L lam σ
      (max ((k : ℝ) + 1) ‖t k‖)
      hlam (le_max_right _ _) hsub hf hsm (hinclude k) (hstop k)
  have henergy : Antitone (fun k =>
      (F (t (k + 1)) - Fstar) + lam * J k) := by
    apply antitone_nat_of_succ_le
    intro k
    have h := algorithm1_energy_step_of_descent F φ gradφ x t Δ δ
      lam c σ hlam hcoef (k + 1) (hcert (k + 1)).1
      (hs (k + 1)) (hD (ht (k + 1)).2 (hxXI (k + 2)).2)
      (hstep (k + 1)) (hstop (k + 1))
    dsimp [J]
    linarith
  have hmean : Filter.Tendsto
      (fun n => Finset.sum (Finset.Ico 0 (n + 1))
        (fun k => (F (t (k + 1)) - Fstar) + c * S k) /
          (n + 1 : ℕ)) Filter.atTop (nhds (0 : ℝ)) := by
    exact algorithm1_source_average_error_vanishes_of_convex_derivatives
      domP domφ domf X P f φ gradf gradφ x t g Δ δ
      lam L σ hlam hc hP hφ hφf hPConvex hfConvex hφConvex
      hfGrad hφGrad hSX v hvP hvI hbelow hxXI htS hcert
      hsmooth hinclude hstop
  have hlastGap : Filter.Tendsto
      (fun k => F (t (k + 1)) - Fstar)
      Filter.atTop (nhds (0 : ℝ)) :=
    last_iterate_gap_vanishes_of_energy
      (fun k => F (t (k + 1)) - Fstar) (fun k => lam * J k)
      (fun k => c * S k)
      hgap (fun k => mul_nonneg hlam.le (hJ k)) henergy hcontrol hmean
  have h := hlastGap.add_const Fstar
  simpa only [sub_add_cancel, zero_add] using h

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem last_objective_tendsto_of_shift
    (F : E → ℝ) (t : ℕ → E) (Fstar : ℝ)
    (h : Filter.Tendsto (fun k => F (t (k + 1)))
      Filter.atTop (nhds Fstar)) :
    Filter.Tendsto (fun k => F (t k))
      Filter.atTop (nhds Fstar) :=
  (Filter.tendsto_add_atTop_iff_nat (f := fun k => F (t k)) 1).mp h

end FullRelative
