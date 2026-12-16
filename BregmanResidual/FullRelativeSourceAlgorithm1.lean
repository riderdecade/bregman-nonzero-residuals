import BregmanResidual.FullRelativeAlgorithm1
import BregmanResidual.FullRelativeDomain
/-!
Algorithm 1 averaged convergence with the original feasible domain and
the source infimum over finite objective points in `Q = closure domφ`.
The source domain identity and growing radius discharge the abstract
near-comparator and eventual-radius premises of FullRelativeAlgorithm1.
-/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem algorithm1_source_average_error_vanishes
    (domP domφ domf : Set E)
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (x t g Δ : ℕ → E) (δ : ℕ → ℝ)
    (lam L σ : ℝ) (hlam : 0 < lam)
    (hc : 0 ≤ lam - L - lam * σ)
    (hP : Convex ℝ domP) (hφ : Convex ℝ domφ)
    (hφf : domφ ⊆ domf)
    (hF : ConvexOn ℝ (domP ∩ domf) (fun z => P z + f z))
    (v : E) (hvP : v ∈ domP) (hvI : v ∈ interior domφ)
    (hbelow : BddBelow
      ((fun z => P z + f z) '' ((domP ∩ domf) ∩ closure domφ)))
    (hxI : ∀ k, x k ∈ interior domφ)
    (htS : ∀ k, t (k + 1) ∈ domP ∩ domφ)
    (hφsupport : ∀ (a b : E), a ∈ domφ → b ∈ interior domφ →
      φ b + inner ℝ (gradφ b) (a - b) ≤ φ a)
    (hsubgrad : ∀ (w : E), w ∈ domP ∩ domφ → ∀ k,
      P (t (k + 1)) - P w ≤
        inner ℝ (g k) (t (k + 1) - w) + δ k)
    (hconvex : ∀ (w : E), w ∈ domP ∩ domφ → ∀ k,
      f (x k) + inner ℝ (gradf (x k)) (w - x k) ≤ f w)
    (hsmooth : ∀ k,
      f (t (k + 1)) ≤ f (x k) +
        inner ℝ (gradf (x k)) (t (k + 1) - x k) +
          L * bregman φ gradφ (t (k + 1)) (x k))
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
  classical
  let S : Set E := domP ∩ domφ
  let W := {w : E // w ∈ S}
  let w : W → E := Subtype.val
  let R : ℕ → ℝ := fun k => max ((k : ℝ) + 1) ‖t k‖
  let m : W → ℕ := fun u =>
    (source_growing_radius_eventually_contains t (w u)).choose
  let Fstar : ℝ :=
    sInf ((fun z => P z + f z) '' ((domP ∩ domf) ∩ closure domφ))
  have hlower (k : ℕ) : Fstar ≤ P (t (k + 1)) + f (t (k + 1)) := by
    have htk := htS k
    exact csInf_le hbelow
      ⟨t (k + 1), ⟨⟨htk.1, hφf htk.2⟩,
        subset_closure htk.2⟩, rfl⟩
  have hcomp (u : W) : Fstar ≤ P (w u) + f (w u) := by
    have hu := u.property
    exact csInf_le hbelow
      ⟨w u, ⟨⟨hu.1, hφf hu.2⟩, subset_closure hu.2⟩, rfl⟩
  have hnear (ε : ℝ) (hε : 0 < ε) :
      ∃ u : W, P (w u) + f (w u) - Fstar < ε := by
    obtain ⟨z, hz, hclose⟩ := source_near_optimal_feasible
      domP domφ domf (fun z => P z + f z)
      hP hφ hφf hF v hvP hvI hbelow ε hε
    exact ⟨⟨z, hz⟩, hclose⟩
  have hR (u : W) (k : ℕ) (hmk : m u ≤ k) : ‖w u‖ ≤ R k := by
    exact (source_growing_radius_eventually_contains t (w u)).choose_spec k hmk
  have hstepD (k : ℕ) :
      0 ≤ bregman φ gradφ (t (k + 1)) (x k) := by
    unfold bregman
    linarith [hφsupport (t (k + 1)) (x k) (htS k).2 (hxI k)]
  have hterminalD (u : W) (n : ℕ) :
      0 ≤ bregman φ gradφ (w u) (x n) := by
    unfold bregman
    linarith [hφsupport (w u) (x n) u.property.2 (hxI n)]
  simpa [Fstar, R, w] using
    (algorithm1_average_error_vanishes_of_stopping_rule
      P f φ gradf gradφ x t g Δ δ R w m
      lam L σ Fstar hlam hc hlower hstepD hterminalD
      hcomp hnear hR
      (fun u k => hsubgrad (w u) u.property k)
      (fun u k => hconvex (w u) u.property k)
      hsmooth hinclude hstop)

end FullRelative
