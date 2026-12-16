import BregmanResidual.FullRelativeBasic
/-!
Finite-tail summation of the two-point descent estimate for Algorithm 1.
The separate per-step theorem in `FullRelativeBasic` supplies `hstep`.
-/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem twoPoint_tail_telescope
    (F φ : E → ℝ) (gradφ : E → E)
    (x t : ℕ → E) (w : E) (lam c : ℝ) (m n : ℕ)
    (hmn : m ≤ n)
    (hstep : ∀ k, m ≤ k → k < n →
      F (t (k + 1)) - F w + c * bregman φ gradφ (t (k + 1)) (x k) ≤
        lam * (bregman φ gradφ w (x k) -
          bregman φ gradφ w (x (k + 1)))) :
    (Finset.sum (Finset.Ico m n) (fun k =>
      (F (t (k + 1)) - F w) +
        c * bregman φ gradφ (t (k + 1)) (x k))) ≤
      lam * (bregman φ gradφ w (x m) -
        bregman φ gradφ w (x n)) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
      rw [Finset.sum_Ico_succ_top hmn]
      have hlast := hstep n hmn (Nat.lt_succ_self n)
      have hprev : ∀ k, m ≤ k → k < n →
          F (t (k + 1)) - F w + c * bregman φ gradφ (t (k + 1)) (x k) ≤
            lam * (bregman φ gradφ w (x k) -
              bregman φ gradφ w (x (k + 1))) := by
        intro k hmk hkn
        exact hstep k hmk (Nat.lt_trans hkn (Nat.lt_succ_self n))
      have hsum := ih hprev
      linarith

theorem twoPoint_tail_comparator_bound
    (F φ : E → ℝ) (gradφ : E → E)
    (x t : ℕ → E) (w : E) (lam c Fstar : ℝ) (m n : ℕ)
    (hmn : m ≤ n) (hlam : 0 ≤ lam)
    (hterminal : 0 ≤ bregman φ gradφ w (x n))
    (hstep : ∀ k, m ≤ k → k < n →
      F (t (k + 1)) - F w + c * bregman φ gradφ (t (k + 1)) (x k) ≤
        lam * (bregman φ gradφ w (x k) -
          bregman φ gradφ w (x (k + 1)))) :
    Finset.sum (Finset.Ico m n) (fun k =>
      (F (t (k + 1)) - Fstar) +
        c * bregman φ gradφ (t (k + 1)) (x k)) ≤
      lam * bregman φ gradφ w (x m) +
        (n - m : ℕ) * (F w - Fstar) := by
  have hsum := twoPoint_tail_telescope F φ gradφ x t w lam c m n hmn hstep
  have hrewrite :
      Finset.sum (Finset.Ico m n) (fun k =>
        (F (t (k + 1)) - Fstar) +
          c * bregman φ gradφ (t (k + 1)) (x k)) =
      Finset.sum (Finset.Ico m n) (fun k =>
        (F (t (k + 1)) - F w) +
          c * bregman φ gradφ (t (k + 1)) (x k)) +
        (n - m : ℕ) * (F w - Fstar) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Nat.card_Ico]
    ring
  rw [hrewrite]
  nlinarith [mul_nonneg hlam hterminal]

end FullRelative
