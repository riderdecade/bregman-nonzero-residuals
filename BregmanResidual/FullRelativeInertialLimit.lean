import BregmanResidual.FullRelativeMomentumUniform
namespace FullRelative

open Filter Topology

theorem source_theta_tendsto_zero
    (θ : ℕ → ℝ) (α : ℝ)
    (hα : 1 < α) (hθpos : ∀ n, 0 < θ n)
    (hupper : ∀ n, θ n ≤ (α - 1) / ((n : ℝ) + α - 1)) :
    Tendsto θ atTop (𝓝 (0 : ℝ)) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      θ n ≤ (α - 1) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hA : 0 ≤ α - 1 := by linarith
    have hd : (n : ℝ) ≤ (n : ℝ) + α - 1 := by linarith
    have hi := one_div_le_one_div_of_le hn0 hd
    have hm := mul_le_mul_of_nonneg_left hi hA
    have hfrac : (α - 1) / ((n : ℝ) + α - 1) ≤
        (α - 1) / (n : ℝ) := by
      simpa [div_eq_mul_inv] using hm
    exact (hupper n).trans hfrac
  have hlim : Tendsto (fun n : ℕ => (α - 1) / (n : ℝ))
      atTop (𝓝 (0 : ℝ)) := tendsto_const_div_atTop_nhds_zero_nat _
  exact squeeze_zero' (Filter.Eventually.of_forall fun n => (hθpos n).le)
    hbound hlim

theorem source_theta_power_tendsto_zero
    (θ : ℕ → ℝ) (α γ : ℝ)
    (hα : 1 < α) (hγ : 1 ≤ γ)
    (hθpos : ∀ n, 0 < θ n)
    (hupper : ∀ n, θ n ≤ (α - 1) / ((n : ℝ) + α - 1)) :
    Tendsto (fun n => (θ n) ^ γ) atTop (𝓝 (0 : ℝ)) := by
  have hθ := source_theta_tendsto_zero θ α hα hθpos hupper
  have hc : ContinuousAt (fun x : ℝ => x ^ γ) 0 :=
    Real.continuousAt_rpow_const 0 γ (.inr (by linarith))
  simpa [Function.comp_def, Real.zero_rpow (by linarith : γ ≠ 0)]
    using hc.tendsto.comp hθ

theorem near_optimal_inertial_objective_tendsto
    {W : Type*} (F : ℕ → ℝ) (value C : W → ℝ)
    (Fstar M : ℝ) (q : ℕ → ℝ)
    (hM : 0 ≤ M) (hgap : ∀ n, Fstar ≤ F n)
    (hnear : ∀ η : ℝ, 0 < η → ∃ w : W, value w - Fstar ≤ η)
    (hq : Tendsto q atTop (𝓝 (0 : ℝ)))
    (hbound : ∀ w n, F n - Fstar ≤
      q n * C w + (1 + M) * (value w - Fstar)) :
    Tendsto F atTop (𝓝 Fstar) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Filter.Eventually.of_forall fun n => by linarith [hgap n]
  · intro a ha
    have hη : 0 < (a - Fstar) / (2 * (1 + M)) := by positivity
    obtain ⟨w, hw⟩ := hnear _ hη
    have hlim : Tendsto (fun n => q n * C w) atTop (𝓝 (0 : ℝ)) := by
      simpa using hq.mul_const (C w)
    have hevent : ∀ᶠ n : ℕ in atTop, q n * C w < (a - Fstar) / 2 :=
      hlim.eventually (eventually_lt_nhds (by linarith : (0:ℝ) < (a - Fstar)/2))
    filter_upwards [hevent] with n hn
    have hwscaled := mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ 1 + M)
    have hboundn := hbound w n
    have hfactor : (1 + M) * ((a - Fstar) / (2 * (1 + M))) =
        (a - Fstar) / 2 := by field_simp
    rw [hfactor] at hwscaled
    linarith

end FullRelative
