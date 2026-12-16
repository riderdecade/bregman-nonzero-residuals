import BregmanResidual.FullRelativeInertialTail
import BregmanResidual.FullRelativeDomain
namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem algorithm2_source_eventual_energy_steps
    (domP domφ domf X : Set E)
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (x z t g Δ : ℕ → E) (δ θ : ℕ → ℝ)
    (γ lam L τ σ : ℝ)
    (hP : ConvexOn ℝ domP P)
    (hφ : ConvexOn ℝ domφ φ)
    (hf : ConvexOn ℝ domf f) (hφf : domφ ⊆ domf)
    (hfgrad : ∀ y ∈ interior domφ,
      HasFDerivAt f (innerSL ℝ (gradf y)) y)
    (hφgrad : ∀ y ∈ interior domφ,
      HasFDerivAt φ (innerSL ℝ (gradφ y)) y)
    (hC : RestrictedInertialSmoothnessOn X domP domφ f φ
      gradf gradφ L τ γ)
    (hx : ∀ k, x k ∈ domP ∩ domφ)
    (ht : ∀ k, t (k + 1) ∈ domP ∩ domφ)
    (hz : ∀ k, z k ∈ interior domφ ∩ X)
    (hθ : ∀ k, 0 < θ k) (hθ1 : ∀ k, θ k ≤ 1)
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
    (w : E) (hw : w ∈ domP ∩ domφ) :
    ∃ m : ℕ, ∀ k ≥ m,
      (θ k) ^ (-γ) *
          ((P (x (k + 1)) + f (x (k + 1))) - (P w + f w)) +
          lam * bregman φ gradφ w (z (k + 1)) ≤
        inertialWeight θ γ k *
          ((P (x k) + f (x k)) - (P w + f w)) +
          lam * bregman φ gradφ w (z k) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ‖w‖
  refine ⟨m, ?_⟩
  intro k hmk
  have hwR : ‖w‖ ≤ (k : ℝ) + 1 := by
    have hmkR : (m : ℝ) ≤ k := by exact_mod_cast hmk
    linarith
  have hh := algorithm2_assumptionsAC_energy_step domP domφ domf X
    P f φ gradf gradφ (x k) (z k) (z (k + 1)) (t (k + 1))
    w (g k) (Δ k) (δ k) (θ k) γ lam L τ σ ((k : ℝ) + 1)
    hP hφ hf hφf hfgrad (hφgrad (z k) (hz k).1)
    hC (hx k) (ht k) hw (hz k) hlam (hθ k) (hθ1 k)
    hcoeff hwR (hcert k) (hinclude k) (hstop k)
  rw [← hupdate k] at hh
  convert hh using 1
  simp only [inertialWeight]
  ring

theorem algorithm2_source_objective_tendsto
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
    (hx : ∀ k, x k ∈ domP ∩ domφ)
    (ht : ∀ k, t (k + 1) ∈ domP ∩ domφ)
    (hz : ∀ k, z k ∈ interior domφ ∩ X)
    (hθ0 : θ 0 = 1) (hθ : ∀ k, 0 < θ k)
    (hθ1 : ∀ k, θ k ≤ 1) (hγ : 1 ≤ γ)
    (hα : γ + 1 ≤ α)
    (hupper : ∀ k, θ k ≤ (α - 1) / ((k : ℝ) + α - 1))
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
  let Fstar : ℝ := sInf ((fun q => P q + f q) ''
    ((domP ∩ domf) ∩ closure domφ))
  let W := {w : E // w ∈ domP ∩ domφ}
  have hF : ConvexOn ℝ (domP ∩ domf) (fun q => P q + f q) := by
    refine ⟨hP.1.inter hf.1, ?_⟩
    intro a ha b hb u v hu hv huv
    have hPa := hP.2 ha.1 hb.1 hu hv huv
    have hfa := hf.2 ha.2 hb.2 hu hv huv
    simp only [smul_eq_mul] at *
    linarith
  have hFl : ∀ k, Fstar ≤ P (x k) + f (x k) := by
    intro k
    exact csInf_le hbelow ⟨x k,
      ⟨⟨(hx k).1, hφf (hx k).2⟩, subset_closure (hx k).2⟩, rfl⟩
  have hV : ∀ w : W, Fstar ≤ P w.1 + f w.1 := by
    intro w
    exact csInf_le hbelow ⟨w.1,
      ⟨⟨w.2.1, hφf w.2.2⟩, subset_closure w.2.2⟩, rfl⟩
  have hnear : ∀ η : ℝ, 0 < η →
      ∃ w : W, (P w.1 + f w.1) - Fstar ≤ η := by
    intro η hη
    obtain ⟨v, hvP, hvI⟩ := hv
    obtain ⟨w, hw, he⟩ := source_near_optimal_feasible
      domP domφ domf (fun q => P q + f q)
      hP.1 hφ.1 hφf hF v hvP hvI hbelow η hη
    exact ⟨⟨w, hw⟩, he.le⟩
  have hD : ∀ w : W, ∀ k,
      0 ≤ bregman φ gradφ w.1 (z k) := by
    intro w k
    have hs := convex_support_of_hasFDerivAt hφ
      (interior_subset (hz k).1) w.2.2 (hφgrad (z k) (hz k).1)
    unfold bregman
    linarith
  have hstart : ∀ w : W, ∃ m : ℕ, ∀ k ≥ m,
      (θ k) ^ (-γ) *
          ((P (x (k + 1)) + f (x (k + 1))) - (P w.1 + f w.1)) +
          lam * bregman φ gradφ w.1 (z (k + 1)) ≤
        inertialWeight θ γ k *
          ((P (x k) + f (x k)) - (P w.1 + f w.1)) +
          lam * bregman φ gradφ w.1 (z k) := by
    intro w
    exact algorithm2_source_eventual_energy_steps domP domφ domf X
      P f φ gradf gradφ x z t g Δ δ θ γ lam L τ σ
      hP hφ hf hφf hfgrad hφgrad hC hx ht hz hθ hθ1
      hlam hcoeff hupdate hcert hinclude hstop w.1 w.2
  exact inertial_source_objective_tendsto_eventual
    (fun k => P (x k) + f (x k))
    (fun w : W => P w.1 + f w.1)
    (fun w : W => fun k => bregman φ gradφ w.1 (z k))
    θ γ α lam Fstar hθ0 hθ hθ1 hγ hα hupper hdefect
    hlam.le hD hFl hV hnear hstart

end FullRelative
