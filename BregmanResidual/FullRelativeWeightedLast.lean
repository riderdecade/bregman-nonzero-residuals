import BregmanResidual.FullRelativeLastIterate
namespace FullRelative

open Filter Topology

/-- The weighted finite inequality behind the source's last-iterate
condition. It follows directly by induction from a one-step
quasi-monotonicity estimate. -/
theorem quasi_antitone_weighted_bound
    (a b : ℕ → ℝ) (q : ℝ)
    (hstep : ∀ k, a (k + 1) ≤ a k + q * b (k + 1)) :
    ∀ n, (n + 1 : ℕ) * a n ≤
      Finset.sum (Finset.Ico 0 (n + 1)) a +
        q * Finset.sum (Finset.Ico 0 (n + 1))
          (fun k => (k : ℝ) * b k) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_Ico_succ_top (Nat.zero_le (n + 1)) a,
        Finset.sum_Ico_succ_top (Nat.zero_le (n + 1))
          (fun k => (k : ℝ) * b k)]
      have hs := hstep n
      push_cast at *
      nlinarith

/-- If both ordinary Cesàro gaps and the weighted discrepancy mean
vanish, the last iterate converges without any optimizer assumption. -/
theorem quasi_antitone_last_tendsto_of_weighted_mean
    (a b : ℕ → ℝ) (q : ℝ)
    (ha : ∀ k, 0 ≤ a k)
    (hstep : ∀ k, a (k + 1) ≤ a k + q * b (k + 1))
    (hmean : Tendsto
      (fun n : ℕ => Finset.sum (Finset.Ico 0 (n + 1)) a / (n + 1 : ℕ))
      atTop (𝓝 (0 : ℝ)))
    (hweighted : Tendsto
      (fun n : ℕ => Finset.sum (Finset.Ico 0 (n + 1))
        (fun k => (k : ℝ) * b k) / (n + 1 : ℕ))
      atTop (𝓝 (0 : ℝ))) :
    Tendsto a atTop (𝓝 (0 : ℝ)) := by
  have hbound := quasi_antitone_weighted_bound a b q hstep
  have hsum : Tendsto
      (fun n : ℕ => Finset.sum (Finset.Ico 0 (n + 1)) a / (n + 1 : ℕ) +
        q * (Finset.sum (Finset.Ico 0 (n + 1))
          (fun k => (k : ℝ) * b k) / (n + 1 : ℕ)))
      atTop (𝓝 (0 : ℝ)) := by
    simpa using hmean.add (hweighted.const_mul q)
  apply squeeze_zero ha ?_ hsum
  intro n
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hb := hbound n
  calc
    a n ≤ (Finset.sum (Finset.Ico 0 (n + 1)) a +
        q * Finset.sum (Finset.Ico 0 (n + 1))
          (fun k => (k : ℝ) * b k)) / (n + 1 : ℕ) := by
      apply (le_div_iff₀ hn).mpr
      nlinarith [hb]
    _ = _ := by ring

theorem energy_mean_zero_of_stop
    (a s j : ℕ → ℝ) (c lam σ : ℝ)
    (hc : 0 < c) (hlam : 0 ≤ lam) (hσ : 0 ≤ σ)
    (ha : ∀ k, 0 ≤ a k) (hs : ∀ k, 0 ≤ s k)
    (hj : ∀ k, 0 ≤ j k)
    (hcontrol : ∀ k, j k ≤ σ * s k)
    (hmean : Tendsto
      (fun n : ℕ => Finset.sum (Finset.Ico 0 (n + 1))
        (fun k => a k + c * s k) / (n + 1 : ℕ))
      atTop (𝓝 (0 : ℝ))) :
    Tendsto
      (fun n : ℕ => Finset.sum (Finset.Ico 0 (n + 1))
        (fun k => a k + lam * j k) / (n + 1 : ℕ))
      atTop (𝓝 (0 : ℝ)) := by
  let M : ℝ := 1 + lam * σ / c
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity
  have hMc : M * c = c + lam * σ := by
    dsimp [M]
    field_simp
  have hpoint (k : ℕ) :
      a k + lam * j k ≤ M * (a k + c * s k) := by
    have hj' := mul_le_mul_of_nonneg_left (hcontrol k) hlam
    have hM1 : 0 ≤ M - 1 := by
      dsimp [M]
      have hd : 0 ≤ lam * σ / c :=
        div_nonneg (mul_nonneg hlam hσ) hc.le
      linarith
    nlinarith [mul_nonneg hM1 (ha k),
      mul_nonneg (by linarith : 0 ≤ c) (hs k)]
  have hbound (n : ℕ) :
      Finset.sum (Finset.Ico 0 (n + 1)) (fun k => a k + lam * j k) ≤
        M * Finset.sum (Finset.Ico 0 (n + 1))
          (fun k => a k + c * s k) := by
    calc
      _ ≤ Finset.sum (Finset.Ico 0 (n + 1))
          (fun k => M * (a k + c * s k)) :=
        Finset.sum_le_sum (fun k _ => hpoint k)
      _ = _ := by rw [Finset.mul_sum]
  have hMmean : Tendsto
      (fun n : ℕ => M * (Finset.sum (Finset.Ico 0 (n + 1))
        (fun k => a k + c * s k) / (n + 1 : ℕ)))
      atTop (𝓝 (0 : ℝ)) := by
    simpa using hmean.const_mul M
  apply squeeze_zero ?_ ?_ hMmean
  · intro n
    apply div_nonneg
    · exact Finset.sum_nonneg (fun k _ =>
        add_nonneg (ha k) (mul_nonneg hlam (hj k)))
    · positivity
  · intro n
    have hn : (0 : ℝ) ≤ (n + 1 : ℕ) := by positivity
    have hb := div_le_div_of_nonneg_right (hbound n) hn
    convert hb using 1 <;> ring

end FullRelative
