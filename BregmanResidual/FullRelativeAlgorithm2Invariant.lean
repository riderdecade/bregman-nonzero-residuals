import BregmanResidual.FullRelativeSourceAlgorithm2
namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem algorithm2_source_x_feasible
    (domP domφ : Set E) (x t : ℕ → E) (θ : ℕ → ℝ)
    (hP : Convex ℝ domP) (hφ : Convex ℝ domφ)
    (hx0 : x 0 ∈ domP ∩ domφ)
    (ht : ∀ k, t (k + 1) ∈ domP ∩ domφ)
    (hθ : ∀ k, 0 ≤ θ k) (hθ1 : ∀ k, θ k ≤ 1)
    (hupdate : ∀ k, x (k + 1) =
      (1 - θ k) • x k + θ k • t (k + 1)) :
    ∀ k, x k ∈ domP ∩ domφ := by
  intro k
  induction k with
  | zero => exact hx0
  | succ k ih =>
      rw [hupdate k]
      have hcoeff : 0 ≤ 1 - θ k := by linarith [hθ1 k]
      have hsum : (1 - θ k) + θ k = 1 := by ring
      exact ⟨hP ih.1 (ht k).1 hcoeff (hθ k) hsum,
        hφ ih.2 (ht k).2 hcoeff (hθ k) hsum⟩

theorem algorithm2_source_objective_tendsto_from_initial
    (domP domφ domf X : Set E)
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (x z t g Δ : ℕ → E) (δ θ : ℕ → ℝ)
    (γ α lam L τ σ : ℝ)
    (hP : ConvexOn ℝ domP P)
    (hφ : ConvexOn ℝ domφ φ)
    (hf : ConvexOn ℝ domf f) (hφf : domφ ⊆ domf)
    (hfgrad : ∀ y ∈ interior domφ,
      HasFDerivAt f (innerSL ℝ (gradf y)) y)
    (hφgrad : ∀ y ∈ interior domφ,
      HasFDerivAt φ (innerSL ℝ (gradφ y)) y)
    (hC : RestrictedInertialSmoothnessOn X domP domφ f φ
      gradf gradφ L τ γ)
    (hv : ∃ v ∈ domP, v ∈ interior domφ)
    (hbelow : BddBelow
      ((fun q => P q + f q) '' ((domP ∩ domf) ∩ closure domφ)))
    (hx0 : x 0 ∈ domP ∩ domφ)
    (ht : ∀ k, t (k + 1) ∈ domP ∩ domφ)
    (hz : ∀ k, z k ∈ interior domφ ∩ X)
    (hθ0 : θ 0 = 1) (hθ : ∀ k, 0 < θ k)
    (hθ1 : ∀ k, θ k ≤ 1) (hγ : 1 ≤ γ)
    (hα : γ + 1 ≤ α)
    (hupper : ∀ k, 1 ≤ k → θ k ≤ (α - 1) / ((k : ℝ) + α - 1))
    (hdefect : ∀ k, 0 ≤ momentumDefect θ γ k)
    (hlam : 0 < lam) (hcoeff : 0 ≤ lam - τ * L - lam * σ)
    (hupdate : ∀ k, x (k + 1) =
      (1 - θ k) • x k + θ k • t (k + 1))
    (hcert : ∀ k, IsDeltaSubgradientOn domP P (g k) (δ k) (t (k + 1)))
    (hinclude : ∀ k, Δ k = g k +
      gradf ((1 - θ k) • x k + θ k • z k) +
      (lam * (θ k) ^ (γ - 1)) •
        (gradφ (z (k + 1)) - gradφ (z k)))
    (hstop : ∀ k,
      bregman φ gradφ (t (k + 1)) (z (k + 1)) +
        (θ k) ^ (1 - γ) *
          (δ k + (‖t (k + 1)‖ + ((k : ℝ) + 1)) * ‖Δ k‖) / lam ≤
      σ * bregman φ gradφ (t (k + 1)) (z k)) :
    Filter.Tendsto (fun n => P (x (n + 1)) + f (x (n + 1)))
      Filter.atTop
      (nhds (sInf ((fun q => P q + f q) ''
        ((domP ∩ domf) ∩ closure domφ)))) := by
  have hx := algorithm2_source_x_feasible domP domφ x t θ
    hP.1 hφ.1 hx0 ht (fun k => (hθ k).le) hθ1 hupdate
  have hupperAll : ∀ k, θ k ≤ (α - 1) / ((k : ℝ) + α - 1) := by
    intro k
    cases k with
    | zero =>
        have ha : α - 1 ≠ 0 := by linarith
        simp [hθ0, ha]
    | succ k => exact hupper (k + 1) (by omega)
  exact algorithm2_source_objective_tendsto domP domφ domf X
    P f φ gradf gradφ x z t g Δ δ θ γ α lam L τ σ
    hP hφ hf hφf hfgrad hφgrad hC hv hbelow hx ht hz
    hθ0 hθ hθ1 hγ hα hupperAll hdefect hlam hcoeff
    hupdate hcert hinclude hstop

end FullRelative
