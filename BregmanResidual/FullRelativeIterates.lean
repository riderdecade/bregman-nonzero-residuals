import BregmanResidual.FullRelativeLastIterate
/-! First Assumption B bridge: eventual Bregman monotonicity for every
finite-domain optimum under the source two-point residual rule. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem optimum_bregman_step
    (Fstar next : ℝ) (dNow dNext s lam c : ℝ)
    (hlam : 0 < lam) (hc : 0 ≤ c)
    (hgap : Fstar ≤ next) (hs : 0 ≤ s)
    (hstep : next - Fstar + c * s ≤ lam * (dNow - dNext)) :
    dNext ≤ dNow := by
  have hcs := mul_nonneg hc hs
  nlinarith

theorem algorithm1_source_optimum_bregman_eventually_antitone
    (domP domφ domf X : Set E)
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (x t g Δ : ℕ → E) (δ : ℕ → ℝ)
    (lam L σ : ℝ) (hlam : 0 < lam)
    (hc : 0 ≤ lam - L - lam * σ)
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
    ∃ m : ℕ, ∀ k, m ≤ k →
      bregman φ gradφ w (x (k + 1)) ≤
        bregman φ gradφ w (x k) := by
  obtain ⟨m, hm⟩ := source_growing_radius_eventually_contains t w
  refine ⟨m, ?_⟩
  intro k hmk
  have hsub := delta_subgradient_comparator (hcert k) hw.1
  have hf := convex_support_of_hasFDerivAt hfConvex
    (hφf (interior_subset (hxXI k).2)) (hφf hw.2)
    (hfGrad (x k) (hxXI k).2)
  have hsm := restricted_smoothness_at_step hsmooth
    (hxXI k) ⟨hSX (htS k), (htS k).2⟩
  have hstep := twoPoint_descent P f φ gradf gradφ
    (x k) (x (k + 1)) (t (k + 1)) w
    (g k) (Δ k) (δ k) L lam σ
    (max ((k : ℝ) + 1) ‖t k‖)
    hlam (hm k hmk) hsub hf hsm (hinclude k) (hstop k)
  have hgap : P w + f w ≤ P (t (k + 1)) + f (t (k + 1)) := by
    rw [hwopt]
    exact csInf_le hbelow
      ⟨t (k + 1), ⟨⟨(htS k).1, hφf (htS k).2⟩,
        subset_closure (htS k).2⟩, rfl⟩
  have hs : 0 ≤ bregman φ gradφ (t (k + 1)) (x k) := by
    unfold bregman
    have hsupport := convex_support_of_hasFDerivAt hφConvex
      (interior_subset (hxXI k).2) (htS k).2
      (hφGrad (x k) (hxXI k).2)
    linarith
  exact optimum_bregman_step (P w + f w)
    (P (t (k + 1)) + f (t (k + 1)))
    (bregman φ gradφ w (x k))
    (bregman φ gradφ w (x (k + 1)))
    (bregman φ gradφ (t (k + 1)) (x k))
    lam (lam - L - lam * σ) hlam hc hgap hs hstep

theorem eventually_antitone_bregman_bounded_of_B2
    (domφ : Set E) (φ : E → ℝ) (gradφ : E → E)
    (w : E) (x : ℕ → E)
    (hxI : ∀ k, x k ∈ interior domφ)
    (hB2 : ∀ α : ℝ,
      Bornology.IsBounded
        {y : E | y ∈ interior domφ ∧ bregman φ gradφ w y ≤ α})
    (hmono : ∃ m : ℕ, ∀ k, m ≤ k →
      bregman φ gradφ w (x (k + 1)) ≤
        bregman φ gradφ w (x k)) :
    Bornology.IsBounded (Set.range x) := by
  obtain ⟨m, hm⟩ := hmono
  have htail (k : ℕ) (hmk : m ≤ k) :
      bregman φ gradφ w (x k) ≤ bregman φ gradφ w (x m) := by
    induction k, hmk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hmk ih => exact (hm k hmk).trans ih
  obtain ⟨Ctail, hCtail⟩ :=
    (hB2 (bregman φ gradφ w (x m))).exists_norm_le
  let Cprefix : ℝ := ∑ i ∈ Finset.Ico 0 m, ‖x i‖
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨max Ctail Cprefix, ?_⟩
  intro y hy
  obtain ⟨k, rfl⟩ := hy
  by_cases hmk : m ≤ k
  · exact (hCtail (x k) ⟨hxI k, htail k hmk⟩).trans (le_max_left _ _)
  · have hk : k ∈ Finset.Ico 0 m :=
      Finset.mem_Ico.mpr ⟨Nat.zero_le k, Nat.lt_of_not_ge hmk⟩
    have hnorm : ‖x k‖ ≤ Cprefix :=
      Finset.single_le_sum (fun i hi => norm_nonneg _) hk
    exact hnorm.trans (le_max_right _ _)

end FullRelative
