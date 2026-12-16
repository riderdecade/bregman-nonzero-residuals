import BregmanResidual.FullRelativeInertialLimit
namespace FullRelative

open Filter Topology

theorem near_optimal_inertial_objective_tendsto_eventual
    {W : Type*} (F : ℕ → ℝ) (value C : W → ℝ)
    (Fstar M : ℝ) (q : ℕ → ℝ)
    (hM : 0 ≤ M) (hgap : ∀ n, Fstar ≤ F n)
    (hnear : ∀ η : ℝ, 0 < η → ∃ w : W, value w - Fstar ≤ η)
    (hq : Tendsto q atTop (𝓝 (0 : ℝ)))
    (hbound : ∀ w, ∃ m : ℕ, ∀ n ≥ m,
      F n - Fstar ≤ q n * C w +
        (1 + M) * (value w - Fstar)) :
    Tendsto F atTop (𝓝 Fstar) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Filter.Eventually.of_forall fun n => by linarith [hgap n]
  · intro a ha
    have hη : 0 < (a - Fstar) / (2 * (1 + M)) := by positivity
    obtain ⟨w, hw⟩ := hnear _ hη
    obtain ⟨m, hwm⟩ := hbound w
    have hlim : Tendsto (fun n => q n * C w) atTop (𝓝 (0 : ℝ)) := by
      simpa using hq.mul_const (C w)
    have hevent : ∀ᶠ n : ℕ in atTop, q n * C w < (a - Fstar) / 2 :=
      hlim.eventually (eventually_lt_nhds (by linarith : (0:ℝ) < (a - Fstar)/2))
    filter_upwards [hevent, eventually_ge_atTop m] with n hn hnm
    have hwscaled := mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ 1 + M)
    have hboundn := hwm n hnm
    have hfactor : (1 + M) * ((a - Fstar) / (2 * (1 + M))) =
        (a - Fstar) / 2 := by field_simp
    rw [hfactor] at hwscaled
    linarith

end FullRelative
