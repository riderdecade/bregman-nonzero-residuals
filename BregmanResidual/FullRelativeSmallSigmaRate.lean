import BregmanResidual.FullRelativeWeightedRate
namespace FullRelative

/-- A nonnegative antitone summable energy has an explicit `O(1/n)`
last-value bound. -/
theorem antitone_summable_rate
    (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hanti : Antitone a) (hsum : Summable a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      a n ≤ C / (n + 1 : ℕ) := by
  let C : ℝ := ∑' k : ℕ, a k
  have hC : 0 ≤ C := tsum_nonneg ha
  refine ⟨C, hC, ?_⟩
  intro n
  have hsumle : Finset.sum (Finset.Ico 0 (n + 1)) a ≤ C :=
    hsum.sum_le_tsum _ (fun k _ => ha k)
  have hfirst : (n + 1 : ℕ) * a n ≤
      Finset.sum (Finset.Ico 0 (n + 1)) a := by
    calc
      (n + 1 : ℕ) * a n =
          ∑ _k ∈ Finset.Ico 0 (n + 1), a n := by
            simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ k ∈ Finset.Ico 0 (n + 1), a k := by
        apply Finset.sum_le_sum
        intro k hk
        exact hanti (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2)
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  exact (le_div_iff₀ hn).mpr (by linarith)

/-- The sharper little-o rate for a summable nonnegative antitone
energy. This uses an arbitrary tail, rather than only the total sum. -/
theorem antitone_summable_little_o
    (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hanti : Antitone a) (hsum : Summable a) :
    Filter.Tendsto (fun n => (n + 1 : ℕ) * a n)
      Filter.atTop (nhds (0 : ℝ)) := by
  have hprefix := hsum.tendsto_sum_tsum_nat
  have htail : Filter.Tendsto
      (fun m => ∑' i : ℕ, a (i + m)) Filter.atTop (nhds (0 : ℝ)) := by
    have hh : Filter.Tendsto
        (fun m : ℕ => (∑' i : ℕ, a i) -
          ∑ i ∈ Finset.range m, a i)
        Filter.atTop (nhds (0 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := ∑' i : ℕ, a i)).sub hprefix
    convert hh using 1
    · ext m
      have hid := hsum.sum_add_tsum_nat_add m
      linarith
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hsmall : ∀ᶠ m : ℕ in Filter.atTop,
      (∑' i : ℕ, a (i + m)) < ε / 2 :=
    htail.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨m, hm⟩ := hsmall.exists
  refine ⟨2 * m, ?_⟩
  intro n hn
  let j := n - m
  have hmle : m ≤ n := by omega
  have hj : j + m = n := by dsimp [j]; omega
  have hshift : Summable (fun i => a (i + m)) :=
    (summable_nat_add_iff m).mpr hsum
  have hsumle : Finset.sum (Finset.Ico 0 (j + 1))
      (fun i => a (i + m)) ≤ ∑' i : ℕ, a (i + m) :=
    hshift.sum_le_tsum _ (fun i _ => ha (i + m))
  have hmon : (j + 1 : ℕ) * a n ≤
      Finset.sum (Finset.Ico 0 (j + 1))
        (fun i => a (i + m)) := by
    calc
      (j + 1 : ℕ) * a n =
          ∑ _i ∈ Finset.Ico 0 (j + 1), a n := by
            simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ i ∈ Finset.Ico 0 (j + 1), a (i + m) := by
        apply Finset.sum_le_sum
        intro i hi
        apply hanti
        have hi' := (Finset.mem_Ico.mp hi).2
        omega
  have htailnonneg : 0 ≤ ∑' i : ℕ, a (i + m) :=
    tsum_nonneg (fun i => ha (i + m))
  have hnle : (n + 1 : ℝ) ≤ 2 * (j + 1 : ℕ) := by
    have hnat : n + 1 ≤ 2 * (j + 1) := by dsimp [j]; omega
    exact_mod_cast hnat
  have hbound : (n + 1 : ℕ) * a n ≤
      2 * (∑' i : ℕ, a (i + m)) := by
    have hmul := mul_le_mul_of_nonneg_right hnle (ha n)
    have hmul2 := mul_le_mul_of_nonneg_left
      (hmon.trans hsumle) (by norm_num : (0 : ℝ) ≤ 2)
    calc
      (n + 1 : ℕ) * a n = ((n : ℝ) + 1) * a n := by push_cast; rfl
      _ ≤ 2 * ((j + 1 : ℕ) * a n) := by
        simpa only [Nat.cast_add, Nat.cast_one, mul_assoc] using hmul
      _ ≤ 2 * (∑' i : ℕ, a (i + m)) := hmul2
  have hnonneg : 0 ≤ (n + 1 : ℕ) * a n :=
    mul_nonneg (Nat.cast_nonneg _) (ha n)
  have hlt : (n + 1 : ℕ) * a n < ε := by linarith
  have hcast : 0 ≤ (n : ℝ) + 1 := by positivity
  simpa [Real.dist_eq, abs_mul, abs_of_nonneg (ha n),
    abs_of_nonneg hcast] using hlt

end FullRelative
