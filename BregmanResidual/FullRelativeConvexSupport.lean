import BregmanResidual.FullRelativeAssumptionABridge
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-! Supporting inequality for a convex finite-domain representative whose
given gradient is its Fréchet derivative at an interior point. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem convex_support_of_hasFDerivAt
    {dom : Set E} {f : E → ℝ} {grad : E} {x w : E}
    (hf : ConvexOn ℝ dom f) (hx : x ∈ dom) (hw : w ∈ dom)
    (hgrad : HasFDerivAt f (innerSL ℝ grad) x) :
    f x + inner ℝ grad (w - x) ≤ f w := by
  let line : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x w
  have hconv : ConvexOn ℝ (line ⁻¹' dom) (f ∘ line) :=
    hf.comp_affineMap line
  have hzero : (0 : ℝ) ∈ line ⁻¹' dom := by
    simpa [line] using hx
  have hone : (1 : ℝ) ∈ line ⁻¹' dom := by
    simpa [line] using hw
  have hderiv : HasDerivAt (f ∘ line) (inner ℝ grad (w - x)) 0 := by
    have hgrad' : HasFDerivAt f (innerSL ℝ grad) (line 0) := by
      simpa [line] using hgrad
    simpa [line] using
      hgrad'.comp_hasDerivAt (0 : ℝ)
        (AffineMap.hasDerivAt_lineMap (a := x) (b := w) (x := 0))
  have h := hconv.le_slope_of_hasDerivAt hzero hone (by norm_num) hderiv
  rw [slope_def_field] at h
  simp only [line, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    Function.comp_apply] at h
  linarith

theorem algorithm1_source_average_error_vanishes_of_convex_derivatives
    (domP domφ domf X : Set E)
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (x t g Δ : ℕ → E) (δ : ℕ → ℝ)
    (lam L σ : ℝ) (hlam : 0 < lam)
    (hc : 0 ≤ lam - L - lam * σ)
    (hP : Convex ℝ domP) (hφ : Convex ℝ domφ)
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
    (htS : ∀ k, t (k + 1) ∈ domP ∩ domφ)
    (hcert : ∀ k, IsDeltaSubgradientOn domP P (g k) (δ k) (t (k + 1)))
    (hsmooth : RestrictedRelativeSmoothnessOn X domφ f φ gradf gradφ L)
    (hinclude : ∀ k,
      Δ k = g k + gradf (x k) +
        lam • (gradφ (x (k + 1)) - gradφ (x k)))
    (hstop : ∀ k,
      δ k / lam + bregman φ gradφ (t (k + 1)) (x (k + 1)) +
        (‖t (k + 1)‖ + max ((k : ℝ) + 1) ‖t k‖) * ‖Δ k‖ / lam ≤
          σ * bregman φ gradφ (t (k + 1)) (x k)) :
    Filter.Tendsto
      (fun n => Finset.sum (Finset.Ico 0 (n + 1))
        (fun k =>
          (P (t (k + 1)) + f (t (k + 1)) -
            sInf ((fun z => P z + f z) ''
              ((domP ∩ domf) ∩ closure domφ))) +
          (lam - L - lam * σ) *
            bregman φ gradφ (t (k + 1)) (x k)) /
              (n + 1 : ℕ))
      Filter.atTop (nhds (0 : ℝ)) := by
  have hPF : Convex ℝ (domP ∩ domf) := hP.inter hfConvex.1
  have hF : ConvexOn ℝ (domP ∩ domf) (fun z => P z + f z) := by
    refine ⟨hPF, ?_⟩
    intro a ha b hb p q hp hq hpq
    have hPineq := hPConvex.2 ha.1 hb.1 hp hq hpq
    have hfineq := hfConvex.2 ha.2 hb.2 hp hq hpq
    simp only [smul_eq_mul] at *
    linarith
  apply algorithm1_source_average_error_vanishes_of_assumptionA_steps
    domP domφ domf X P f φ gradf gradφ x t g Δ δ
    lam L σ hlam hc hP hφ hφf hF hSX v hvP hvI hbelow
    hxXI htS
  · intro a b ha hb
    exact convex_support_of_hasFDerivAt hφConvex
      (interior_subset hb) ha (hφGrad b hb)
  · exact hcert
  · intro w hw k
    exact convex_support_of_hasFDerivAt hfConvex
      (hφf (interior_subset (hxXI k).2)) (hφf hw.2)
      (hfGrad (x k) (hxXI k).2)
  · exact hsmooth
  · exact hinclude
  · exact hstop

end FullRelative
