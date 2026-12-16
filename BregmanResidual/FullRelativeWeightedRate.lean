import BregmanResidual.FullRelativeWeightedLast
import BregmanResidual.FullRelativeTailSummable
namespace FullRelative

/-- Summable energy and summable index-weighted discrepancy give the
source last-iterate `O(1/n)` bound. -/
theorem quasi_antitone_rate_of_weighted_summable
    (a b : ℕ → ℝ) (q : ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hq : 0 ≤ q)
    (hstep : ∀ k, a (k + 1) ≤ a k + q * b (k + 1))
    (haSum : Summable a)
    (hbWeighted : Summable (fun k : ℕ => (k : ℝ) * b k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      a n ≤ C / (n + 1 : ℕ) := by
  let C : ℝ := (∑' k : ℕ, a k) + q * ∑' k : ℕ, (k : ℝ) * b k
  have hnonnegA : 0 ≤ ∑' k : ℕ, a k :=
    tsum_nonneg ha
  have hnonnegB : 0 ≤ ∑' k : ℕ, (k : ℝ) * b k :=
    tsum_nonneg (fun k => mul_nonneg (Nat.cast_nonneg k) (hb k))
  have hC : 0 ≤ C := add_nonneg hnonnegA (mul_nonneg hq hnonnegB)
  refine ⟨C, hC, ?_⟩
  intro n
  have hA := haSum.sum_le_tsum (Finset.Ico 0 (n + 1))
    (fun k _ => ha k)
  have hB := hbWeighted.sum_le_tsum (Finset.Ico 0 (n + 1))
    (fun k _ => mul_nonneg (Nat.cast_nonneg k) (hb k))
  have hbound := quasi_antitone_weighted_bound a b q hstep n
  have hqB := mul_le_mul_of_nonneg_left hB hq
  have htotal : (n + 1 : ℕ) * a n ≤ C := by
    dsimp [C]
    linarith
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  exact (le_div_iff₀ hn).mpr (by nlinarith [htotal])

/-- The comparator telescope at an attained minimum makes both the
objective gaps and Bregman step terms summable. -/
theorem attained_comparator_energy_summable
    (a s d j : ℕ → ℝ) (c lam σ : ℝ)
    (hc : 0 < c) (hlam : 0 ≤ lam)
    (ha : ∀ k, 0 ≤ a k) (hs : ∀ k, 0 ≤ s k)
    (hd : ∀ k, 0 ≤ d k) (hj : ∀ k, 0 ≤ j k)
    (hcontrol : ∀ k, j k ≤ σ * s k)
    (m : ℕ)
    (hstep : ∀ k ≥ m,
      a k + c * s k ≤ lam * (d k - d (k + 1))) :
    Summable (fun k => a k + lam * j k) := by
  have hsum : Summable (fun k => a k + c * s k) :=
    summable_of_eventual_descent
      (fun k => a k + c * s k) d lam hlam
      (fun k => add_nonneg (ha k) (mul_nonneg hc.le (hs k)))
      hd m hstep
  have hsumA : Summable a :=
    Summable.of_nonneg_of_le ha
      (fun k => le_add_of_nonneg_right (mul_nonneg hc.le (hs k))) hsum
  have hsumCS : Summable (fun k => c * s k) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg hc.le (hs k))
      (fun k => le_add_of_nonneg_left (ha k)) hsum
  have hsumS : Summable s := by
    have hh := hsumCS.mul_left c⁻¹
    convert hh using 1
    ext k
    field_simp
  have hsumJ : Summable j :=
    Summable.of_nonneg_of_le hj hcontrol (hsumS.mul_left σ)
  exact hsumA.add (hsumJ.mul_left lam)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The source Algorithm 1 rate when the optimum is attained in the
finite comparison domain and the index-weighted two-point discrepancy
is summable. -/
theorem algorithm1_source_rate_of_weighted_summable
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
        ((domP ∩ domf) ∩ closure domφ)))
    (hweighted : Summable (fun k : ℕ => (k : ℝ) *
      bregman φ gradφ (t (k + 1)) (x (k + 1)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (P (t (n + 1)) + f (t (n + 1))) -
        sInf ((fun z => P z + f z) ''
          ((domP ∩ domf) ∩ closure domφ)) ≤ C / (n + 1 : ℕ) := by
  let F : E → ℝ := fun z => P z + f z
  let Fstar : ℝ := sInf (F '' ((domP ∩ domf) ∩ closure domφ))
  let c : ℝ := lam - L - lam * σ
  let S : ℕ → ℝ := fun k => bregman φ gradφ (t (k + 1)) (x k)
  let J : ℕ → ℝ := fun k => bregman φ gradφ (t (k + 1)) (x (k + 1))
  let a : ℕ → ℝ := fun k => F (t (k + 1)) - Fstar
  let A : ℕ → ℝ := fun k => a k + lam * J k
  let d : ℕ → ℝ := fun k => bregman φ gradφ w (x k)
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
  obtain ⟨C, hC, hrate⟩ :=
    quasi_antitone_rate_of_weighted_summable A J lam
      hA hJ hlam.le hquasi hsumA hweighted
  refine ⟨C, hC, ?_⟩
  intro n
  exact (le_add_of_nonneg_right (mul_nonneg hlam.le (hJ n))).trans
    (hrate n)

end FullRelative
