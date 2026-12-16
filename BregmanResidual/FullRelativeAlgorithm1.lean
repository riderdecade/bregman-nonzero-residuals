import BregmanResidual.FullRelativeCesaro
/-!
Algorithm 1: the original two-point residual stopping rule implies vanishing
Cesàro mean of the objective gap plus weighted Bregman descent, under explicit
pointwise source inequalities and near-optimal comparator hypotheses.
Extended-real domains and the paper's Assumption A are not yet packaged here.
-/

namespace FullRelative

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem algorithm1_average_error_vanishes_of_stopping_rule
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (x t g Δ : ℕ → E) (δ R : ℕ → ℝ)
    (w : W → E) (m : W → ℕ)
    (lam L σ Fstar : ℝ) (hlam : 0 < lam)
    (hc : 0 ≤ lam - L - lam * σ)
    (hlower : ∀ k, Fstar ≤ P (t (k + 1)) + f (t (k + 1)))
    (hstepD : ∀ k, 0 ≤ bregman φ gradφ (t (k + 1)) (x k))
    (hterminalD : ∀ u n, 0 ≤ bregman φ gradφ (w u) (x n))
    (hcomp : ∀ u, Fstar ≤ P (w u) + f (w u))
    (hnear : ∀ ε : ℝ, 0 < ε →
      ∃ u, P (w u) + f (w u) - Fstar < ε)
    (hR : ∀ u k, m u ≤ k → ‖w u‖ ≤ R k)
    (hsubgrad : ∀ u k,
      P (t (k + 1)) - P (w u) ≤
        inner ℝ (g k) (t (k + 1) - w u) + δ k)
    (hconvex : ∀ u k,
      f (x k) + inner ℝ (gradf (x k)) (w u - x k) ≤ f (w u))
    (hsmooth : ∀ k,
      f (t (k + 1)) ≤ f (x k) +
        inner ℝ (gradf (x k)) (t (k + 1) - x k) +
          L * bregman φ gradφ (t (k + 1)) (x k))
    (hinclude : ∀ k,
      Δ k = g k + gradf (x k) +
        lam • (gradφ (x (k + 1)) - gradφ (x k)))
    (hstop : ∀ k,
      δ k / lam + bregman φ gradφ (t (k + 1)) (x (k + 1)) +
        (‖t (k + 1)‖ + R k) * ‖Δ k‖ / lam ≤
          σ * bregman φ gradφ (t (k + 1)) (x k)) :
    Filter.Tendsto
      (fun n => Finset.sum (Finset.Ico 0 (n + 1))
        (fun k => (P (t (k + 1)) + f (t (k + 1)) - Fstar) +
          (lam - L - lam * σ) *
            bregman φ gradφ (t (k + 1)) (x k)) /
              (n + 1 : ℕ))
      Filter.atTop (nhds (0 : ℝ)) := by
  have hstep (u : W) (k : ℕ) (hmk : m u ≤ k) :=
    twoPoint_descent P f φ gradf gradφ
      (x k) (x (k + 1)) (t (k + 1)) (w u)
      (g k) (Δ k) (δ k) L lam σ (R k)
      hlam (hR u k hmk) (hsubgrad u k) (hconvex u k)
      (hsmooth k) (hinclude k) (hstop k)
  exact twoPoint_average_error_vanishes_of_eventual_steps
    (fun z => P z + f z) φ gradφ x t w m
    lam (lam - L - lam * σ) Fstar hlam.le hc
    hlower hstepD hterminalD hcomp hnear hstep

end FullRelative
