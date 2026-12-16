import BregmanResidual.FullRelativeSmallSigmaRate
namespace FullRelative

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The source small-tolerance branch of Algorithm 1 with an attained
optimum has the stronger `o(1/n)` last-iterate gap. -/
theorem algorithm1_source_small_sigma_little_o
    (domP domφ domf X : Set E)
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (x t g Δ : ℕ → E) (δ : ℕ → ℝ)
    (lam L σ : ℝ) (hlam : 0 < lam)
    (hσ : 0 < σ) (hσsmall : σ ≤ (lam - L) / (2 * lam))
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
    Tendsto (fun n => (n + 1 : ℕ) *
      ((P (t (n + 1)) + f (t (n + 1))) -
        sInf ((fun z => P z + f z) ''
          ((domP ∩ domf) ∩ closure domφ))))
      atTop (𝓝 (0 : ℝ)) := by
  let F : E → ℝ := fun z => P z + f z
  let Fstar : ℝ := sInf (F '' ((domP ∩ domf) ∩ closure domφ))
  let c : ℝ := lam - L - lam * σ
  let S : ℕ → ℝ := fun k => bregman φ gradφ (t (k + 1)) (x k)
  let J : ℕ → ℝ := fun k => bregman φ gradφ (t (k + 1)) (x (k + 1))
  let a : ℕ → ℝ := fun k => F (t (k + 1)) - Fstar
  let A : ℕ → ℝ := fun k => a k + lam * J k
  let d : ℕ → ℝ := fun k => bregman φ gradφ w (x k)
  have hcoef : lam * σ ≤ c := by
    dsimp [c]
    have hh := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hlam)).mp hσsmall
    nlinarith
  have hc : 0 < c := by
    have hh := mul_pos hlam hσ
    linarith
  have hD {z b : E} (hz : z ∈ domφ) (hb : b ∈ interior domφ) :
      0 ≤ bregman φ gradφ z b := by
    unfold bregman
    have hs := convex_support_of_hasFDerivAt hφConvex
      (interior_subset hb) hz (hφGrad b hb)
    linarith
  have hS (k : ℕ) : 0 ≤ S k := hD (htS k).2 (hxXI k).2
  have hJ (k : ℕ) : 0 ≤ J k := hD (htS k).2 (hxXI (k + 1)).2
  have hd (k : ℕ) : 0 ≤ d k := hD hw.2 (hxXI k).2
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
  obtain ⟨m, hm⟩ := source_growing_radius_eventually_contains t w
  have hstep (k : ℕ) (hmk : m ≤ k) :
      a k + c * S k ≤ lam * (d k - d (k + 1)) := by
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
    dsimp [a, c, S, d, F, Fstar]
    linarith [hwopt]
  have hsumA : Summable A :=
    attained_comparator_energy_summable a S d J c lam σ
      hc hlam.le ha hS hd hJ hcontrol m hstep
  have hanti : Antitone A := by
    apply antitone_nat_of_succ_le
    intro k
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
    have hJcontrol := mul_le_mul_of_nonneg_left (hcontrol (k + 1)) hlam.le
    have hcoefS := mul_le_mul_of_nonneg_right hcoef (hS (k + 1))
    dsimp [A, a, J, S, F, Fstar]
    nlinarith [mul_nonneg hlam.le hterminal]
  have hA (k : ℕ) : 0 ≤ A k :=
    add_nonneg (ha k) (mul_nonneg hlam.le (hJ k))
  have hAO := antitone_summable_little_o A hA hanti hsumA
  apply squeeze_zero
    (fun n => mul_nonneg (Nat.cast_nonneg _) (ha n))
    ?_ hAO
  intro n
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg hlam.le (hJ n)))
    (Nat.cast_nonneg _)

end FullRelative
