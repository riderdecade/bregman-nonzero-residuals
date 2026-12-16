import BregmanResidual.FullRelativeInertialTail
import BregmanResidual.FullRelativeAlgorithm2Invariant
namespace FullRelative

/-- An attained comparator removes the momentum-defect term from the
comparator-dependent tail estimate.  This is the scalar rate step used for
the source Algorithm 2 relative-rule result. -/
theorem inertial_attained_comparator_rate
    {W : Type*} (F : ℕ → ℝ) (V : W → ℝ)
    (D : W → ℕ → ℝ) (θ : ℕ → ℝ) (γ α lam Fstar : ℝ)
    (w : W) (hw : V w = Fstar)
    (hθpos : ∀ k, 0 < θ k) (hγ : 0 ≤ γ)
    (hupper : ∀ k, θ k ≤ (α - 1) / ((k : ℝ) + α - 1))
    (hlam : 0 ≤ lam) (hD : ∀ k, 0 ≤ D w k)
    (hbelow : ∀ k, Fstar ≤ F k)
    (hdefect : ∀ k, 0 ≤ momentumDefect θ γ k)
    (hstart : ∃ m : ℕ, ∀ k ≥ m,
      (θ k) ^ (-γ) * (F (k + 1) - V w) + lam * D w (k + 1) ≤
        inertialWeight θ γ k * (F k - V w) + lam * D w k) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n ≥ m,
      F (n + 1) - Fstar ≤
        ((α - 1) / ((n : ℝ) + α - 1)) ^ γ * C := by
  obtain ⟨m, hm⟩ := hstart
  let C := max 0 (inertialPotential F V D θ γ lam w m)
  refine ⟨m, C, le_max_left _ _, ?_⟩
  intro n hmn
  have ht := inertial_comparator_tail_bound F V D θ γ lam Fstar
    w m n hmn hθpos hlam hD hbelow hdefect hm
  rw [hw] at ht
  simp only [sub_self, mul_zero, add_zero] at ht
  have hθpow : 0 ≤ (θ n) ^ γ := (Real.rpow_pos_of_pos (hθpos n) _).le
  have hC : inertialPotential F V D θ γ lam w m ≤ C := le_max_right _ _
  have hfirst := mul_le_mul_of_nonneg_left hC hθpow
  have hpower : (θ n) ^ γ ≤
      ((α - 1) / ((n : ℝ) + α - 1)) ^ γ :=
    Real.rpow_le_rpow (hθpos n).le (hupper n) hγ
  have hsecond := mul_le_mul_of_nonneg_right hpower (le_max_left 0 (inertialPotential F V D θ γ lam w m))
  exact ht.trans (hfirst.trans hsecond)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The source Algorithm 2 relative rule has an explicit eventual power rate
when its optimum lies in the finite comparison domain. -/
theorem algorithm2_source_attained_rate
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
    (hbelow : BddBelow
      ((fun q => P q + f q) '' ((domP ∩ domf) ∩ closure domφ)))
    (hx0 : x 0 ∈ domP ∩ domφ)
    (ht : ∀ k, t (k + 1) ∈ domP ∩ domφ)
    (hz : ∀ k, z k ∈ interior domφ ∩ X)
    (hθ0 : θ 0 = 1) (hθ : ∀ k, 0 < θ k)
    (hθ1 : ∀ k, θ k ≤ 1) (hγ : 1 ≤ γ)
    (hα : γ + 1 ≤ α)
    (hupper : ∀ k, 1 ≤ k →
      θ k ≤ (α - 1) / ((k : ℝ) + α - 1))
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
      σ * bregman φ gradφ (t (k + 1)) (z k))
    (w : E) (hw : w ∈ domP ∩ domφ)
    (hopt : P w + f w =
      sInf ((fun q => P q + f q) ''
        ((domP ∩ domf) ∩ closure domφ))) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n ≥ m,
      (P (x (n + 1)) + f (x (n + 1))) -
        sInf ((fun q => P q + f q) ''
          ((domP ∩ domf) ∩ closure domφ)) ≤
        ((α - 1) / ((n : ℝ) + α - 1)) ^ γ * C := by
  let Fstar : ℝ := sInf ((fun q => P q + f q) ''
    ((domP ∩ domf) ∩ closure domφ))
  have hx := algorithm2_source_x_feasible domP domφ x t θ
    hP.1 hφ.1 hx0 ht (fun k => (hθ k).le) hθ1 hupdate
  have hupperAll : ∀ k, θ k ≤ (α - 1) / ((k : ℝ) + α - 1) := by
    intro k
    cases k with
    | zero =>
        have ha : α - 1 ≠ 0 := by linarith
        simp [hθ0, ha]
    | succ k => exact hupper (k + 1) (by omega)
  have hFl : ∀ k, Fstar ≤ P (x k) + f (x k) := by
    intro k
    exact csInf_le hbelow ⟨x k,
      ⟨⟨(hx k).1, hφf (hx k).2⟩, subset_closure (hx k).2⟩, rfl⟩
  have hD : ∀ k, 0 ≤ bregman φ gradφ w (z k) := by
    intro k
    have hs := convex_support_of_hasFDerivAt hφ
      (interior_subset (hz k).1) hw.2 (hφgrad (z k) (hz k).1)
    unfold bregman
    linarith
  have hstart := algorithm2_source_eventual_energy_steps
    domP domφ domf X P f φ gradf gradφ x z t g Δ δ θ γ lam L τ σ
    hP hφ hf hφf hfgrad hφgrad hC hx ht hz hθ hθ1
    hlam hcoeff hupdate hcert hinclude hstop w hw
  exact inertial_attained_comparator_rate
    (fun k => P (x k) + f (x k))
    (fun _ : Unit => P w + f w)
    (fun _ : Unit => fun k => bregman φ gradφ w (z k))
    θ γ α lam Fstar () hopt hθ (by linarith)
    hupperAll hlam.le hD hFl hdefect hstart

end FullRelative
