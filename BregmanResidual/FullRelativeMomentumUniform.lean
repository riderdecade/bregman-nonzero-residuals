import BregmanResidual.FullRelativeMomentumGrowth
namespace FullRelative

theorem scaled_polynomial_bound
    (u A d n γ : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hA : 0 ≤ A)
    (hd : 0 < d) (hn : 0 ≤ n) (hnd : n ≤ d)
    (hγ : 1 ≤ γ) (huA : u ≤ A / d) :
    u ^ γ * (1 + n * d ^ (γ - 1)) ≤ 1 + A ^ γ := by
  have hγ0 : 0 ≤ γ := by linarith
  have hγm : 0 ≤ γ - 1 := by linarith
  have hpow1 : u ^ γ ≤ 1 := by
    simpa using Real.rpow_le_rpow hu hu1 hγ0
  have hpowA : u ^ γ ≤ (A / d) ^ γ :=
    Real.rpow_le_rpow hu huA hγ0
  have hdpow : d ^ γ = d ^ (γ - 1) * d := by
    calc
      _ = d ^ ((γ - 1) + 1) := by congr 1; ring
      _ = d ^ (γ - 1) * d ^ (1 : ℝ) := Real.rpow_add hd _ _
      _ = d ^ (γ - 1) * d := by simp
  have hdpowpos : 0 < d ^ (γ - 1) := Real.rpow_pos_of_pos hd _
  have hfactor : (A / d) ^ γ * (n * d ^ (γ - 1)) =
      A ^ γ * (n / d) := by
    rw [Real.div_rpow hA hd.le]
    rw [hdpow]
    field_simp [ne_of_gt hd, ne_of_gt hdpowpos]
  have hmul : u ^ γ * (n * d ^ (γ - 1)) ≤ A ^ γ * (n / d) := by
    calc
      _ ≤ (A / d) ^ γ * (n * d ^ (γ - 1)) :=
        mul_le_mul_of_nonneg_right hpowA
          (mul_nonneg hn (Real.rpow_nonneg hd.le _))
      _ = _ := hfactor
  have hratio : n / d ≤ 1 := (div_le_iff₀ hd).mpr (by nlinarith)
  have hA0 : 0 ≤ A ^ γ := Real.rpow_nonneg hA _
  have hlast : A ^ γ * (n / d) ≤ A ^ γ := by
    nlinarith [mul_nonneg hA0 (sub_nonneg.mpr hratio)]
  nlinarith

theorem source_momentum_defect_uniform_bound
    (θ : ℕ → ℝ) (γ α : ℝ)
    (hθ0 : θ 0 = 1) (hθpos : ∀ k, 0 < θ k)
    (hθle : ∀ k, θ k ≤ 1) (hγ : 1 ≤ γ)
    (hα : γ + 1 ≤ α)
    (hupper : ∀ k, θ k ≤ (α - 1) / ((k : ℝ) + α - 1))
    (hdefect : ∀ k, 0 ≤ momentumDefect θ γ k) :
    ∀ n, (θ n) ^ γ *
        Finset.sum (Finset.Ico 0 n) (momentumDefect θ γ) ≤
      1 + (α - 1) ^ γ := by
  intro n
  let A : ℝ := α - 1
  let d : ℝ := (n : ℝ) + γ
  have hA : 0 < A := by dsimp [A]; linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have hnd : (n : ℝ) ≤ d := by dsimp [d]; linarith
  have hden : 0 < (n : ℝ) + A := by dsimp [A]; linarith
  have hdenle : d ≤ (n : ℝ) + A := by dsimp [d, A]; linarith
  have huA : θ n ≤ A / d := by
    have hh : A / ((n : ℝ) + A) ≤ A / d := by
      have hi := one_div_le_one_div_of_le hd hdenle
      have hm := mul_le_mul_of_nonneg_left hi hA.le
      simpa [div_eq_mul_inv] using hm
    have hupper' : θ n ≤ A / ((n : ℝ) + A) := by
      simpa [A, sub_eq_add_neg, add_assoc] using hupper n
    exact hupper'.trans hh
  have hsum := momentum_defect_polynomial_bound θ γ n hθ0
    hθpos hθle hγ hdefect
  have hpowpos : 0 ≤ (θ n) ^ γ := (Real.rpow_pos_of_pos (hθpos n) _).le
  have hprod := mul_le_mul_of_nonneg_left hsum hpowpos
  have hscaled := scaled_polynomial_bound (θ n) A d (n : ℝ) γ
    (hθpos n).le (hθle n) hA.le hd (Nat.cast_nonneg n) hnd hγ huA
  dsimp [d, A] at hscaled
  nlinarith

end FullRelative
