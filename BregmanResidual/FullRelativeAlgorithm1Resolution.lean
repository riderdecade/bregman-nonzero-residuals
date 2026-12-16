import BregmanResidual.FullRelativeWeightedSource
import BregmanResidual.FullRelativeSmallSigmaSource
import BregmanResidual.FullRelativeOptimumValues
namespace FullRelative

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The three source Algorithm 1 last-value alternatives under the new
certifiable nonzero two-point stopping rule. -/
theorem algorithm1_source_last_objective_by_cases
    (domP domφ domf X : Set E)
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (x t g Δ : ℕ → E) (δ : ℕ → ℝ)
    (lam L σ : ℝ) (hlam : 0 < lam)
    (hσ : 0 < σ) (hσbound : σ < (lam - L) / lam)
    (hφf : domφ ⊆ domf)
    (hPConvex : ConvexOn ℝ domP P)
    (hfConvex : ConvexOn ℝ domf f)
    (hφConvex : ConvexOn ℝ domφ φ)
    (hfGrad : ∀ a ∈ interior domφ,
      HasFDerivAt f (innerSL ℝ (gradf a)) a)
    (hφGrad : ∀ a ∈ interior domφ,
      HasFDerivAt φ (innerSL ℝ (gradφ a)) a)
    (hSX : domP ∩ domφ ⊆ X)
    (v : E) (hvP : v ∈ domP) (hvI : v ∈ interior domφ)
    (hbelow : BddBelow
      ((fun z => P z + f z) '' ((domP ∩ domf) ∩ closure domφ)))
    (hxXI : ∀ k, x k ∈ X ∩ interior domφ)
    (ht0 : t 0 ∈ domP ∩ domφ)
    (htS : ∀ k, t (k + 1) ∈ domP ∩ domφ)
    (hcert : ∀ k, IsDeltaSubgradientOn domP P (g k) (δ k) (t (k + 1)))
    (hsmooth : RestrictedRelativeSmoothnessOn X domφ f φ gradf gradφ L)
    (hinclude : ∀ k,
      Δ k = g k + gradf (x k) +
        lam • (gradφ (x (k + 1)) - gradφ (x k)))
    (hstop : ∀ k,
      δ k / lam + bregman φ gradφ (t (k + 1)) (x (k + 1)) +
        (‖t (k + 1)‖ + max ((k : ℝ) + 1) ‖t k‖) * ‖Δ k‖ / lam ≤
          σ * bregman φ gradφ (t (k + 1)) (x k))
    (hbranch :
      (∃ w ∈ domP ∩ domφ,
        P w + f w = sInf ((fun z => P z + f z) ''
          ((domP ∩ domf) ∩ closure domφ))) ∨
      σ ≤ (lam - L) / (2 * lam) ∨
      Tendsto (fun n : ℕ => Finset.sum (Finset.Ico 0 (n + 1))
        (fun k => (k : ℝ) *
          bregman φ gradφ (t (k + 1)) (x (k + 1))) /
            (n + 1 : ℕ)) atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun k => P (t k) + f (t k)) atTop
      (𝓝 (sInf ((fun z => P z + f z) ''
        ((domP ∩ domf) ∩ closure domφ)))) := by
  have hc : 0 < lam - L - lam * σ := by
    have hh := (lt_div_iff₀ hlam).mp hσbound
    nlinarith
  rcases hbranch with ⟨w, hw, hwopt⟩ | hsmall | hweighted
  · have hshift := algorithm1_source_last_objective_tendsto_of_optimum
      domP domφ domf X P f φ gradf gradφ x t g Δ δ
      lam L σ hlam hc hφf hfConvex hφConvex hfGrad hφGrad
      hSX hbelow hxXI htS hcert hsmooth hinclude hstop
      w hw hwopt
    exact last_objective_tendsto_of_shift
      (fun z => P z + f z) t _ hshift
  · have hcoef : lam * σ ≤ lam - L - lam * σ := by
      have hh := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hlam)).mp hsmall
      nlinarith
    have hshift := algorithm1_source_last_objective_tendsto
      domP domφ domf X P f φ gradf gradφ x t g Δ δ
      lam L σ hlam hσ.le hcoef hPConvex.1 hφConvex.1 hφf
      hPConvex hfConvex hφConvex hfGrad hφGrad
      hSX v hvP hvI hbelow hxXI ht0 htS hcert hsmooth
      hinclude hstop
    exact last_objective_tendsto_of_shift
      (fun z => P z + f z) t _ hshift
  · exact algorithm1_source_last_objective_of_weighted_discrepancy
      domP domφ domf X P f φ gradf gradφ x t g Δ δ
      lam L σ hlam hσ hσbound hPConvex.1 hφConvex.1 hφf
      hPConvex hfConvex hφConvex hfGrad hφGrad hSX
      v hvP hvI hbelow hxXI htS hcert hsmooth hinclude hstop
      hweighted

end FullRelative
