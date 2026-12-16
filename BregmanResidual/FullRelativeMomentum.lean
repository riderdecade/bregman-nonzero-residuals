import BregmanResidual.FullRelativeInertialEnergy
/-! Algebraic source momentum defect identities for (4.2b). -/

namespace FullRelative

noncomputable def momentumDefect (θ : ℕ → ℝ) (γ : ℝ) (k : ℕ) : ℝ :=
  (θ k) ^ (-γ) - (1 - θ (k + 1)) * (θ (k + 1)) ^ (-γ)

theorem momentumDefect_split
    (θ : ℕ → ℝ) (γ : ℝ) (k : ℕ)
    (hθ : 0 < θ (k + 1)) :
    momentumDefect θ γ k =
      (θ k) ^ (-γ) - (θ (k + 1)) ^ (-γ) +
        (θ (k + 1)) ^ (1 - γ) := by
  have hp : θ (k + 1) * (θ (k + 1)) ^ (-γ) =
      (θ (k + 1)) ^ (1 - γ) := by
    calc
      _ = (θ (k + 1)) ^ (1 : ℝ) * (θ (k + 1)) ^ (-γ) := by simp
      _ = (θ (k + 1)) ^ ((1 : ℝ) + -γ) :=
        (Real.rpow_add hθ _ _).symm
      _ = (θ (k + 1)) ^ (1 - γ) := by ring
  unfold momentumDefect
  nlinarith

theorem momentumDefect_sum_identity
    (θ : ℕ → ℝ) (γ : ℝ) (m n : ℕ) (hmn : m ≤ n)
    (hθ : ∀ k, 0 < θ k) :
    Finset.sum (Finset.Ico m n) (momentumDefect θ γ) =
      (θ m) ^ (-γ) - (θ n) ^ (-γ) +
        Finset.sum (Finset.Ico m n) (fun k => (θ (k + 1)) ^ (1 - γ)) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
      rw [Finset.sum_Ico_succ_top hmn, Finset.sum_Ico_succ_top hmn,
        momentumDefect_split θ γ n (hθ (n + 1))]
      linarith

theorem momentum_lower_step
    (u v γ : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hv1 : v ≤ 1) (hγ : 1 ≤ γ)
    (hdefect : 0 ≤ u ^ (-γ) - (1 - v) * v ^ (-γ)) :
    u / (1 + u) ≤ v := by
  have hbase : 0 ≤ 1 - v := by linarith
  have hbase1 : 1 - v ≤ 1 := by linarith
  have hpowbase : (1 - v) ^ γ ≤ 1 - v :=
    Real.rpow_le_self_of_le_one hbase hbase1 hγ
  have hvpow : 0 ≤ v ^ (-γ) := (Real.rpow_pos_of_pos hv _).le
  have hpowbound : (1 - v) ^ γ * v ^ (-γ) ≤ u ^ (-γ) := by
    nlinarith [mul_le_mul_of_nonneg_right hpowbase hvpow]
  have hqpow : ((1 - v) / v) ^ γ ≤ (1 / u) ^ γ := by
    rw [Real.div_rpow hbase hv.le,
      Real.div_rpow (by norm_num : (0:ℝ) ≤ 1) hu.le]
    simpa [Real.rpow_neg hv.le, Real.rpow_neg hu.le,
      div_eq_mul_inv] using hpowbound
  have hq : (1 - v) / v ≤ 1 / u :=
    (Real.rpow_le_rpow_iff (div_nonneg hbase hv.le)
      (div_nonneg (by norm_num) hu.le) (by linarith : 0 < γ)).mp hqpow
  apply (div_le_iff₀ (by linarith : 0 < 1 + u)).mpr
  have hmul := (div_le_iff₀ hv).mp hq
  field_simp [ne_of_gt hu] at hmul
  nlinarith [mul_pos hu hv]

theorem momentum_lower_bound
    (θ : ℕ → ℝ) (γ : ℝ)
    (hθ0 : θ 0 = 1) (hθpos : ∀ k, 0 < θ k)
    (hθle : ∀ k, θ k ≤ 1)
    (hγ : 1 ≤ γ)
    (hdefect : ∀ k, 0 ≤ momentumDefect θ γ k) :
    ∀ k : ℕ, 1 / ((k : ℝ) + γ) ≤ θ k := by
  intro k
  induction k with
  | zero =>
      have hh : (1 : ℝ) / γ ≤ 1 :=
        (div_le_iff₀ (by linarith : 0 < γ)).mpr (by linarith)
      simpa [hθ0] using hh
  | succ k ih =>
      have hstep := momentum_lower_step (θ k) (θ (k + 1)) γ
        (hθpos k) (hθpos (k + 1)) (hθle (k + 1)) hγ
        (hdefect k)
      have hd : 0 < (k : ℝ) + γ := by exact_mod_cast (show (0:ℝ) < (k:ℝ) + γ by positivity)
      have hmul : 1 ≤ θ k * ((k : ℝ) + γ) := by
        have := (div_le_iff₀ hd).mp ih
        nlinarith
      have hmon : 1 / ((k : ℝ) + γ + 1) ≤ θ k / (1 + θ k) := by
        apply (div_le_div_iff₀ (by linarith : 0 < (k:ℝ) + γ + 1)
          (by linarith [hθpos k] : 0 < 1 + θ k)).mpr
        nlinarith
      have hcast : ((k + 1 : ℕ) : ℝ) + γ = (k : ℝ) + γ + 1 := by norm_num; ring
      rw [hcast]
      exact hmon.trans hstep

end FullRelative
