import BregmanResidual.FullRelativeSourceAlgorithm1
/-!
The pointwise inequalities used by the Algorithm 1 proof are obtained here
from the source's delta-subgradient certificate and restricted relative
smoothness on its closed convex set `X`. No values outside finite domains are
used. The first-order support properties of the differentiable convex
functions are still explicit hypotheses.
-/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The source's `g ∈ ∂_δ P(t)`, with only finite-domain values inspected. -/
def IsDeltaSubgradientOn (domP : Set E) (P : E → ℝ)
    (g : E) (δ : ℝ) (t : E) : Prop :=
  0 ≤ δ ∧ t ∈ domP ∧
    ∀ w ∈ domP, P w ≥ P t + inner ℝ g (w - t) - δ

/-- Definition 2.1: restricted relative smoothness on the source set `X`. -/
def RestrictedRelativeSmoothnessOn
    (X domφ : Set E) (f φ : E → ℝ) (gradf gradφ : E → E)
    (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ a ∈ X ∩ interior domφ, ∀ b ∈ X ∩ domφ,
    f b ≤ f a + inner ℝ (gradf a) (b - a) +
      L * bregman φ gradφ b a

theorem delta_subgradient_comparator
    {domP : Set E} {P : E → ℝ} {g : E} {δ : ℝ} {t w : E}
    (hg : IsDeltaSubgradientOn domP P g δ t) (hw : w ∈ domP) :
    P t - P w ≤ inner ℝ g (t - w) + δ := by
  have h := hg.2.2 w hw
  rw [show w - t = -(t - w) by abel, inner_neg_right] at h
  linarith

theorem restricted_smoothness_at_step
    {X domφ : Set E} {f φ : E → ℝ} {gradf gradφ : E → E}
    {L : ℝ} {a b : E}
    (hs : RestrictedRelativeSmoothnessOn X domφ f φ gradf gradφ L)
    (ha : a ∈ X ∩ interior domφ) (hb : b ∈ X ∩ domφ) :
    f b ≤ f a + inner ℝ (gradf a) (b - a) +
      L * bregman φ gradφ b a :=
  hs.2 a ha b hb

theorem algorithm1_source_average_error_vanishes_of_assumptionA_steps
    (domP domφ domf X : Set E)
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (x t g Δ : ℕ → E) (δ : ℕ → ℝ)
    (lam L σ : ℝ) (hlam : 0 < lam)
    (hc : 0 ≤ lam - L - lam * σ)
    (hP : Convex ℝ domP) (hφ : Convex ℝ domφ)
    (hφf : domφ ⊆ domf)
    (hF : ConvexOn ℝ (domP ∩ domf) (fun z => P z + f z))
    (hSX : domP ∩ domφ ⊆ X)
    (v : E) (hvP : v ∈ domP) (hvI : v ∈ interior domφ)
    (hbelow : BddBelow
      ((fun z => P z + f z) '' ((domP ∩ domf) ∩ closure domφ)))
    (hxXI : ∀ k, x k ∈ X ∩ interior domφ)
    (htS : ∀ k, t (k + 1) ∈ domP ∩ domφ)
    (hφsupport : ∀ (a b : E), a ∈ domφ → b ∈ interior domφ →
      φ b + inner ℝ (gradφ b) (a - b) ≤ φ a)
    (hcert : ∀ k, IsDeltaSubgradientOn domP P (g k) (δ k) (t (k + 1)))
    (hfSupport : ∀ (w : E), w ∈ domP ∩ domφ → ∀ k,
      f (x k) + inner ℝ (gradf (x k)) (w - x k) ≤ f w)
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
  apply algorithm1_source_average_error_vanishes
    domP domφ domf P f φ gradf gradφ x t g Δ δ
    lam L σ hlam hc hP hφ hφf hF v hvP hvI hbelow
    (fun k => (hxXI k).2) htS hφsupport
  · intro w hw k
    exact delta_subgradient_comparator (hcert k) hw.1
  · exact hfSupport
  · intro k
    exact restricted_smoothness_at_step hsmooth (hxXI k)
      ⟨hSX (htS k), (htS k).2⟩
  · exact hinclude
  · exact hstop

end FullRelative
