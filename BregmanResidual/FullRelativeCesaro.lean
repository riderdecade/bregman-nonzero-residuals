import BregmanResidual.FullRelativeTelescoping
/-!
The scalar finite-tail argument used after the Algorithm 1 comparator bound.
It turns arbitrarily accurate fixed comparators into vanishing nonnegative
Cesàro means. The application to the original iterates still requires the
domain and level-set hypotheses from the source.
-/

namespace FullRelative

theorem finite_average_vanishes
    {W : Type*} (a : ℕ → ℝ) (C e : W → ℝ)
    (ha : ∀ k, 0 ≤ a k)
    (hbound : ∀ w n,
      Finset.sum (Finset.Ico 0 (n + 1)) a ≤
        C w + (n + 1 : ℕ) * e w)
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ w, e w < ε) :
    Filter.Tendsto
      (fun n => Finset.sum (Finset.Ico 0 (n + 1)) a / (n + 1 : ℕ))
      Filter.atTop (nhds (0 : ℝ)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨w, hw⟩ := hnear (ε / 2) (by linarith)
  have hC : Filter.Tendsto (fun n : ℕ => C w / (n + 1 : ℕ))
      Filter.atTop (nhds (0 : ℝ)) := by
    have hzero := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hmul : Filter.Tendsto
        (fun n : ℕ => C w * (1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds (C w * 0)) := tendsto_const_nhds.mul hzero
    simpa [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using hmul
  obtain ⟨N, hsmall⟩ := (Metric.tendsto_atTop.mp hC) (ε / 2) (by linarith)
  refine ⟨N, ?_⟩
  intro n hnN
  have hn := hsmall n hnN
  have hden : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hsum_nonneg : 0 ≤ Finset.sum (Finset.Ico 0 (n + 1)) a :=
    Finset.sum_nonneg (fun k _ => ha k)
  have hdiv :
      Finset.sum (Finset.Ico 0 (n + 1)) a / (n + 1 : ℕ) ≤
        C w / (n + 1 : ℕ) + e w := by
    apply (div_le_iff₀ hden).mpr
    have heq : (C w / (n + 1 : ℕ) + e w) * (n + 1 : ℕ) =
        C w + (n + 1 : ℕ) * e w := by
      field_simp [ne_of_gt hden]
    rw [heq]
    exact hbound w n
  simp only [dist_zero_right, Real.norm_eq_abs] at hn ⊢
  have hCn := abs_lt.mp hn
  apply abs_lt.mpr
  constructor
  · have hnonneg := div_nonneg hsum_nonneg hden.le
    linarith
  · linarith

theorem finite_average_vanishes_of_eventual_tail
    {W : Type*} (a : ℕ → ℝ) (C e : W → ℝ) (m : W → ℕ)
    (ha : ∀ k, 0 ≤ a k)
    (he : ∀ w, 0 ≤ e w)
    (htail : ∀ w n, m w ≤ n + 1 →
      Finset.sum (Finset.Ico (m w) (n + 1)) a ≤
        C w + ((n + 1 - m w : ℕ) : ℝ) * e w)
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ w, e w < ε) :
    Filter.Tendsto
      (fun n => Finset.sum (Finset.Ico 0 (n + 1)) a / (n + 1 : ℕ))
      Filter.atTop (nhds (0 : ℝ)) := by
  let C' (w : W) : ℝ :=
    Finset.sum (Finset.Ico 0 (m w)) a + max (C w) 0
  have hglobal (w : W) (n : ℕ) :
      Finset.sum (Finset.Ico 0 (n + 1)) a ≤
        C' w + (n + 1 : ℕ) * e w := by
    by_cases hmn : m w ≤ n + 1
    · have hsplit := Finset.sum_Ico_consecutive a (Nat.zero_le (m w)) hmn
      have htail' := htail w n hmn
      have hsub : ((n + 1 - m w : ℕ) : ℝ) ≤ (n + 1 : ℕ) := by
        exact_mod_cast Nat.sub_le (n + 1) (m w)
      have hmul := mul_le_mul_of_nonneg_right hsub (he w)
      have hmax : C w ≤ max (C w) 0 := le_max_left _ _
      dsimp [C']
      linarith
    · have hnm : n + 1 ≤ m w := by omega
      have hsplit := Finset.sum_Ico_consecutive a (Nat.zero_le (n + 1)) hnm
      have htail_nonneg :
          0 ≤ Finset.sum (Finset.Ico (n + 1) (m w)) a :=
        Finset.sum_nonneg (fun k _ => ha k)
      have hmax : 0 ≤ max (C w) 0 := le_max_right _ _
      have hmul : 0 ≤ (n + 1 : ℕ) * e w :=
        mul_nonneg (by positivity) (he w)
      dsimp [C']
      linarith
  exact finite_average_vanishes a C' e ha hglobal hnear

theorem twoPoint_average_error_vanishes_of_eventual_steps
    {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F φ : E → ℝ) (gradφ : E → E)
    (x t : ℕ → E) (w : W → E) (m : W → ℕ)
    (lam c Fstar : ℝ) (hlam : 0 ≤ lam) (hc : 0 ≤ c)
    (hlower : ∀ k, Fstar ≤ F (t (k + 1)))
    (hstepD : ∀ k, 0 ≤ bregman φ gradφ (t (k + 1)) (x k))
    (hterminalD : ∀ u n, 0 ≤ bregman φ gradφ (w u) (x n))
    (hcomp : ∀ u, Fstar ≤ F (w u))
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ u, F (w u) - Fstar < ε)
    (hstep : ∀ u k, m u ≤ k →
      F (t (k + 1)) - F (w u) +
        c * bregman φ gradφ (t (k + 1)) (x k) ≤
          lam * (bregman φ gradφ (w u) (x k) -
            bregman φ gradφ (w u) (x (k + 1)))) :
    Filter.Tendsto
      (fun n => Finset.sum (Finset.Ico 0 (n + 1))
        (fun k => F (t (k + 1)) - Fstar +
          c * bregman φ gradφ (t (k + 1)) (x k)) /
            (n + 1 : ℕ))
      Filter.atTop (nhds (0 : ℝ)) := by
  let a (k : ℕ) : ℝ := F (t (k + 1)) - Fstar +
    c * bregman φ gradφ (t (k + 1)) (x k)
  have ha (k : ℕ) : 0 ≤ a k := by
    dsimp [a]
    exact add_nonneg (sub_nonneg.mpr (hlower k))
      (mul_nonneg hc (hstepD k))
  have htail (u : W) (n : ℕ) (hmn : m u ≤ n + 1) :
      Finset.sum (Finset.Ico (m u) (n + 1)) a ≤
        lam * bregman φ gradφ (w u) (x (m u)) +
          ((n + 1 - m u : ℕ) : ℝ) * (F (w u) - Fstar) := by
    have hprev : ∀ k, m u ≤ k → k < n + 1 →
        F (t (k + 1)) - F (w u) +
          c * bregman φ gradφ (t (k + 1)) (x k) ≤
            lam * (bregman φ gradφ (w u) (x k) -
              bregman φ gradφ (w u) (x (k + 1))) := by
      intro k hmk _
      exact hstep u k hmk
    exact twoPoint_tail_comparator_bound F φ gradφ x t (w u)
      lam c Fstar (m u) (n + 1) hmn hlam
      (hterminalD u (n + 1)) hprev
  have hresult := finite_average_vanishes_of_eventual_tail a
    (fun u => lam * bregman φ gradφ (w u) (x (m u)))
    (fun u => F (w u) - Fstar) m ha
    (fun u => sub_nonneg.mpr (hcomp u)) htail hnear
  exact hresult

end FullRelative
