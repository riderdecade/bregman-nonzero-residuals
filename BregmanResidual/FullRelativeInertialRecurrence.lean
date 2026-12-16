import BregmanResidual.FullRelativeInertialLimit
namespace FullRelative

open Filter Topology

noncomputable def inertialWeight (θ : ℕ → ℝ) (γ : ℝ) (k : ℕ) : ℝ :=
  (1 - θ k) * (θ k) ^ (-γ)

noncomputable def inertialPotential {W : Type*}
    (F : ℕ → ℝ) (V : W → ℝ) (D : W → ℕ → ℝ)
    (θ : ℕ → ℝ) (γ lam : ℝ) (w : W) (k : ℕ) : ℝ :=
  inertialWeight θ γ k * (F k - V w) + lam * D w k

theorem inertial_source_energy_recurrence
    {W : Type*} (F : ℕ → ℝ) (V : W → ℝ)
    (D : W → ℕ → ℝ) (θ : ℕ → ℝ) (γ lam Fstar : ℝ)
    (hbelow : ∀ k, Fstar ≤ F k)
    (hdefect : ∀ k, 0 ≤ momentumDefect θ γ k)
    (hstep : ∀ w k,
      (θ k) ^ (-γ) * (F (k + 1) - V w) + lam * D w (k + 1) ≤
        inertialWeight θ γ k * (F k - V w) + lam * D w k) :
    ∀ w k, inertialPotential F V D θ γ lam w (k + 1) ≤
      inertialPotential F V D θ γ lam w k +
        momentumDefect θ γ k * (V w - Fstar) := by
  intro w k
  have hh := inertial_energy_reweight (F k) (F (k + 1))
    (V w) Fstar (lam * D w k) (lam * D w (k + 1))
    (inertialWeight θ γ k) ((θ k) ^ (-γ))
    (inertialWeight θ γ (k + 1)) (hbelow (k + 1))
    (hdefect k) (hstep w k)
  simpa [inertialPotential, inertialWeight, momentumDefect] using hh

theorem inertial_source_potential_tail
    {W : Type*} (F : ℕ → ℝ) (V : W → ℝ)
    (D : W → ℕ → ℝ) (θ : ℕ → ℝ) (γ lam Fstar : ℝ)
    (hbelow : ∀ k, Fstar ≤ F k)
    (hdefect : ∀ k, 0 ≤ momentumDefect θ γ k)
    (hstep : ∀ w k,
      (θ k) ^ (-γ) * (F (k + 1) - V w) + lam * D w (k + 1) ≤
        inertialWeight θ γ k * (F k - V w) + lam * D w k) :
    ∀ w n, inertialPotential F V D θ γ lam w n ≤
      inertialPotential F V D θ γ lam w 0 +
        (Finset.sum (Finset.Ico 0 n) (momentumDefect θ γ)) *
          (V w - Fstar) := by
  intro w n
  have hr := inertial_source_energy_recurrence F V D θ γ lam Fstar
    hbelow hdefect hstep w
  have hh := inertial_energy_finite_telescope
    (inertialPotential F V D θ γ lam w)
    (fun j => momentumDefect θ γ (j - 1)) (V w - Fstar)
    0 n (Nat.zero_le n) (by
      intro k _
      simpa using hr k)
  simpa using hh

theorem inertial_source_comparator_bound
    {W : Type*} (F : ℕ → ℝ) (V : W → ℝ)
    (D : W → ℕ → ℝ) (θ : ℕ → ℝ) (γ lam Fstar : ℝ)
    (hθ0 : θ 0 = 1) (hθpos : ∀ k, 0 < θ k)
    (hlam : 0 ≤ lam) (hD : ∀ w k, 0 ≤ D w k)
    (hbelow : ∀ k, Fstar ≤ F k)
    (hdefect : ∀ k, 0 ≤ momentumDefect θ γ k)
    (hstep : ∀ w k,
      (θ k) ^ (-γ) * (F (k + 1) - V w) + lam * D w (k + 1) ≤
        inertialWeight θ γ k * (F k - V w) + lam * D w k) :
    ∀ w n, F (n + 1) - Fstar ≤
      (θ n) ^ γ * (lam * D w 0) +
        (1 + (θ n) ^ γ *
          Finset.sum (Finset.Ico 0 n) (momentumDefect θ γ)) *
            (V w - Fstar) := by
  intro w n
  have ht := inertial_source_potential_tail F V D θ γ lam Fstar
    hbelow hdefect hstep w n
  have hstepn := hstep w n
  have hA0 : inertialPotential F V D θ γ lam w 0 =
      lam * D w 0 := by simp [inertialPotential, inertialWeight, hθ0]
  rw [hA0] at ht
  have hDnext := mul_nonneg hlam (hD w (n + 1))
  change (θ n) ^ (-γ) * (F (n + 1) - V w) + lam * D w (n + 1) ≤
    inertialPotential F V D θ γ lam w n at hstepn
  have hbound : (θ n) ^ (-γ) * (F (n + 1) - V w) ≤
      lam * D w 0 +
        (Finset.sum (Finset.Ico 0 n) (momentumDefect θ γ)) *
          (V w - Fstar) := by
    linarith [hstepn, ht]
  have hq : 0 < (θ n) ^ γ := Real.rpow_pos_of_pos (hθpos n) _
  have hprod : (θ n) ^ γ * (θ n) ^ (-γ) = 1 := by
    rw [← Real.rpow_add (hθpos n)]
    simp
  have hm := mul_le_mul_of_nonneg_left hbound hq.le
  have hcancel : (θ n) ^ γ * ((θ n) ^ (-γ) * (F (n + 1) - V w)) =
      F (n + 1) - V w := by rw [← mul_assoc, hprod, one_mul]
  rw [hcancel] at hm
  nlinarith

theorem inertial_source_objective_tendsto
    {W : Type*} (F : ℕ → ℝ) (V : W → ℝ)
    (D : W → ℕ → ℝ) (θ : ℕ → ℝ) (γ α lam Fstar : ℝ)
    (hθ0 : θ 0 = 1) (hθpos : ∀ k, 0 < θ k)
    (hθle : ∀ k, θ k ≤ 1) (hγ : 1 ≤ γ)
    (hα : γ + 1 ≤ α)
    (hupper : ∀ k, θ k ≤ (α - 1) / ((k : ℝ) + α - 1))
    (hdefect : ∀ k, 0 ≤ momentumDefect θ γ k)
    (hlam : 0 ≤ lam) (hD : ∀ w k, 0 ≤ D w k)
    (hbelow : ∀ k, Fstar ≤ F k)
    (hVbelow : ∀ w, Fstar ≤ V w)
    (hnear : ∀ η : ℝ, 0 < η → ∃ w : W, V w - Fstar ≤ η)
    (hstep : ∀ w k,
      (θ k) ^ (-γ) * (F (k + 1) - V w) + lam * D w (k + 1) ≤
        inertialWeight θ γ k * (F k - V w) + lam * D w k) :
    Tendsto (fun n => F (n + 1)) atTop (𝓝 Fstar) := by
  let M : ℝ := 1 + (α - 1) ^ γ
  have hαpos : 1 < α := by linarith
  have hq := source_theta_power_tendsto_zero θ α γ hαpos hγ hθpos hupper
  have hM : 0 ≤ M := by
    have hA : 0 ≤ α - 1 := by linarith
    exact add_nonneg (by norm_num) (Real.rpow_nonneg hA _)
  have huniform := source_momentum_defect_uniform_bound θ γ α
    hθ0 hθpos hθle hγ hα hupper hdefect
  have hbound : ∀ w n, F (n + 1) - Fstar ≤
      (θ n) ^ γ * (lam * D w 0) + (1 + M) * (V w - Fstar) := by
    intro w n
    have hh := inertial_source_comparator_bound F V D θ γ lam Fstar
      hθ0 hθpos hlam hD hbelow hdefect hstep w n
    have hmul := mul_le_mul_of_nonneg_right (huniform n)
      (sub_nonneg.mpr (hVbelow w))
    nlinarith
  exact near_optimal_inertial_objective_tendsto
    (fun n => F (n + 1)) V (fun w => lam * D w 0) Fstar M
    (fun n => (θ n) ^ γ) hM (fun n => hbelow (n + 1))
    hnear hq hbound

end FullRelative
