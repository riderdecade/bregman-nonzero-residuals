import BregmanResidual.FullRelativeMomentum
/-! A coarse polynomial defect bound sufficient for source Algorithm 2
objective convergence; the original published estimate is sharper. -/

namespace FullRelative

theorem inverse_power_of_lower_bound
    (u d γ : ℝ) (_hu : 0 < u) (hd : 0 < d)
    (hγ : 1 ≤ γ) (hlower : 1 / d ≤ u) :
    u ^ (1 - γ) ≤ d ^ (γ - 1) := by
  have hbase : 0 < 1 / d := div_pos (by norm_num) hd
  have hh := Real.rpow_le_rpow_of_nonpos hbase hlower
    (by linarith : 1 - γ ≤ 0)
  have hident : (1 / d) ^ (1 - γ) = d ^ (γ - 1) := by
    rw [Real.div_rpow (by norm_num : (0:ℝ) ≤ 1) hd.le]
    simp only [Real.one_rpow, one_div]
    have hexp : 1 - γ = -(γ - 1) := by ring
    rw [hexp, Real.rpow_neg hd.le]
    simp
  rw [hident] at hh
  exact hh

theorem momentum_power_sum_bound
    (θ : ℕ → ℝ) (γ : ℝ) (n : ℕ)
    (hγ : 1 ≤ γ) (hθpos : ∀ k, 0 < θ k)
    (hlower : ∀ k : ℕ, 1 / ((k : ℝ) + γ) ≤ θ k) :
    Finset.sum (Finset.Ico 0 n)
      (fun k => (θ (k + 1)) ^ (1 - γ)) ≤
      (n : ℝ) * ((n : ℝ) + γ) ^ (γ - 1) := by
  have hden : 0 < (n : ℝ) + γ := by positivity
  have hterm : ∀ k ∈ Finset.Ico 0 n,
      (θ (k + 1)) ^ (1 - γ) ≤ ((n : ℝ) + γ) ^ (γ - 1) := by
    intro k hk
    have hklt : k < n := (Finset.mem_Ico.mp hk).2
    have hk_le : ((k + 1 : ℕ) : ℝ) + γ ≤ (n : ℝ) + γ := by
      have hh : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show k + 1 ≤ n by omega)
      linarith
    have hkden : 0 < ((k + 1 : ℕ) : ℝ) + γ := by positivity
    have hkbound : 1 / ((n : ℝ) + γ) ≤ θ (k + 1) :=
      (one_div_le_one_div_of_le hkden hk_le).trans (hlower (k + 1))
    exact inverse_power_of_lower_bound (θ (k + 1))
      ((n : ℝ) + γ) γ (hθpos (k + 1)) hden hγ hkbound
  calc
    _ ≤ Finset.sum (Finset.Ico 0 n)
        (fun _ => ((n : ℝ) + γ) ^ (γ - 1)) :=
          Finset.sum_le_sum hterm
    _ = (n : ℝ) * ((n : ℝ) + γ) ^ (γ - 1) := by simp

theorem momentum_defect_polynomial_bound
    (θ : ℕ → ℝ) (γ : ℝ) (n : ℕ)
    (hθ0 : θ 0 = 1) (hθpos : ∀ k, 0 < θ k)
    (hθle : ∀ k, θ k ≤ 1) (hγ : 1 ≤ γ)
    (hdefect : ∀ k, 0 ≤ momentumDefect θ γ k) :
    Finset.sum (Finset.Ico 0 n) (momentumDefect θ γ) ≤
      1 + (n : ℝ) * ((n : ℝ) + γ) ^ (γ - 1) := by
  have hlower := momentum_lower_bound θ γ hθ0 hθpos hθle hγ hdefect
  have hsum := momentumDefect_sum_identity θ γ 0 n (Nat.zero_le n) hθpos
  have hpower := momentum_power_sum_bound θ γ n hγ hθpos hlower
  have hnnonneg : 0 ≤ (θ n) ^ (-γ) := (Real.rpow_pos_of_pos (hθpos n) _).le
  simp only [hθ0, Real.one_rpow] at hsum
  linarith

end FullRelative
