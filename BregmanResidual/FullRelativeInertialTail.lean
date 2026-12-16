import BregmanResidual.FullRelativeInertialRecurrence
import BregmanResidual.FullRelativeInertialEventual
namespace FullRelative

open Filter Topology

theorem inertial_comparator_tail_bound
    {W : Type*} (F : ℕ → ℝ) (V : W → ℝ)
    (D : W → ℕ → ℝ) (θ : ℕ → ℝ) (γ lam Fstar : ℝ)
    (w : W) (m n : ℕ) (hmn : m ≤ n)
    (hθpos : ∀ k, 0 < θ k)
    (hlam : 0 ≤ lam) (hD : ∀ k, 0 ≤ D w k)
    (hbelow : ∀ k, Fstar ≤ F k)
    (hdefect : ∀ k, 0 ≤ momentumDefect θ γ k)
    (hstep : ∀ k ≥ m,
      (θ k) ^ (-γ) * (F (k + 1) - V w) + lam * D w (k + 1) ≤
        inertialWeight θ γ k * (F k - V w) + lam * D w k) :
    F (n + 1) - Fstar ≤
      (θ n) ^ γ * inertialPotential F V D θ γ lam w m +
      (1 + (θ n) ^ γ *
        Finset.sum (Finset.Ico m n) (momentumDefect θ γ)) *
          (V w - Fstar) := by
  have hr : ∀ k ≥ m,
      inertialPotential F V D θ γ lam w (k + 1) ≤
        inertialPotential F V D θ γ lam w k +
          momentumDefect θ γ k * (V w - Fstar) := by
    intro k hmk
    have hh := inertial_energy_reweight (F k) (F (k + 1))
      (V w) Fstar (lam * D w k) (lam * D w (k + 1))
      (inertialWeight θ γ k) ((θ k) ^ (-γ))
      (inertialWeight θ γ (k + 1)) (hbelow (k + 1))
      (hdefect k) (hstep k hmk)
    simpa [inertialPotential, inertialWeight, momentumDefect] using hh
  have ht := inertial_energy_finite_telescope
    (inertialPotential F V D θ γ lam w)
    (fun j => momentumDefect θ γ (j - 1)) (V w - Fstar)
    m n hmn (by intro k hk; simpa using hr k hk)
  have hsumEq : (Finset.Ico m n).sum
      (fun k => momentumDefect θ γ (k + 1 - 1)) =
      (Finset.Ico m n).sum (momentumDefect θ γ) := by
    apply Finset.sum_congr rfl
    intro k _
    simp
  rw [hsumEq] at ht
  have hstepn := hstep n hmn
  change (θ n) ^ (-γ) * (F (n + 1) - V w) + lam * D w (n + 1) ≤
    inertialPotential F V D θ γ lam w n at hstepn
  have hDnext := mul_nonneg hlam (hD (n + 1))
  have hbound : (θ n) ^ (-γ) * (F (n + 1) - V w) ≤
      inertialPotential F V D θ γ lam w m +
        (Finset.sum (Finset.Ico m n) (momentumDefect θ γ)) *
          (V w - Fstar) := by
    linarith [ht, hstepn]
  have hq : 0 < (θ n) ^ γ := Real.rpow_pos_of_pos (hθpos n) _
  have hprod : (θ n) ^ γ * (θ n) ^ (-γ) = 1 := by
    rw [← Real.rpow_add (hθpos n)]
    simp
  have hm := mul_le_mul_of_nonneg_left hbound hq.le
  have hcancel : (θ n) ^ γ * ((θ n) ^ (-γ) * (F (n + 1) - V w)) =
      F (n + 1) - V w := by rw [← mul_assoc, hprod, one_mul]
  rw [hcancel] at hm
  nlinarith

theorem inertial_source_objective_tendsto_eventual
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
    (hstart : ∀ w, ∃ m : ℕ, ∀ k ≥ m,
      (θ k) ^ (-γ) * (F (k + 1) - V w) + lam * D w (k + 1) ≤
        inertialWeight θ γ k * (F k - V w) + lam * D w k) :
    Tendsto (fun n => F (n + 1)) atTop (𝓝 Fstar) := by
  classical
  let m : W → ℕ := fun w => (hstart w).choose
  let C : W → ℝ := fun w => inertialPotential F V D θ γ lam w (m w)
  let M : ℝ := 1 + (α - 1) ^ γ
  have hM : 0 ≤ M := by
    have hA : 0 ≤ α - 1 := by linarith
    exact add_nonneg (by norm_num) (Real.rpow_nonneg hA _)
  have hq := source_theta_power_tendsto_zero θ α γ
    (by linarith : 1 < α) hγ hθpos hupper
  have huniform := source_momentum_defect_uniform_bound θ γ α
    hθ0 hθpos hθle hγ hα hupper hdefect
  have hbound : ∀ w, ∃ m₀ : ℕ, ∀ n ≥ m₀,
      F (n + 1) - Fstar ≤ (θ n) ^ γ * C w +
        (1 + M) * (V w - Fstar) := by
    intro w
    refine ⟨m w, ?_⟩
    intro n hmn
    have hs := (hstart w).choose_spec
    have ht := inertial_comparator_tail_bound F V D θ γ lam Fstar
      w (m w) n hmn hθpos hlam (hD w) hbelow hdefect hs
    have hsubset : Finset.Ico (m w) n ⊆ Finset.Ico 0 n := by
      intro k hk
      exact Finset.mem_Ico.mpr ⟨Nat.zero_le k, (Finset.mem_Ico.mp hk).2⟩
    have hsumle : (Finset.Ico (m w) n).sum (momentumDefect θ γ) ≤
        (Finset.Ico 0 n).sum (momentumDefect θ γ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro k _ _
      exact hdefect k
    have hqpos : 0 ≤ (θ n) ^ γ := (Real.rpow_pos_of_pos (hθpos n) _).le
    have hqsum := mul_le_mul_of_nonneg_left hsumle hqpos
    have hsumM : (θ n) ^ γ *
        (Finset.Ico (m w) n).sum (momentumDefect θ γ) ≤ M :=
      hqsum.trans (huniform n)
    have hE : 0 ≤ V w - Fstar := sub_nonneg.mpr (hVbelow w)
    have hweighted := mul_le_mul_of_nonneg_right
      (add_le_add_left hsumM 1) hE
    dsimp [C] at *
    nlinarith
  exact near_optimal_inertial_objective_tendsto_eventual
    (fun n => F (n + 1)) V C Fstar M (fun n => (θ n) ^ γ)
    hM (fun n => hbelow (n + 1)) hnear hq hbound

end FullRelative
