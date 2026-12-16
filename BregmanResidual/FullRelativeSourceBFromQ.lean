import BregmanResidual.FullRelativeQOptimumFeasible
namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem sourceA1A5B_algorithm1_two_sequences_converge_of_Q_optimum
    (P f phi : E → EReal) (gradf gradphi : E → E)
    (Q X : Set E) (x t g Delta : ℕ → E) (delta : ℕ → ℝ)
    (lam L sigma : ℝ)
    (hA : SourceProblemA1A4 P f phi gradf gradphi Q X L)
    (hlam : 0 < lam) (hsigma : 0 < sigma)
    (hsigmaBound : sigma < (lam - L) / lam)
    (hx : ∀ k, x k ∈ X ∩ interior (eRealFiniteDomain phi))
    (ht : ∀ k, t (k + 1) ∈
      eRealFiniteDomain P ∩ eRealFiniteDomain phi)
    (hcert : ∀ k, IsDeltaSubgradientOn (eRealFiniteDomain P)
      (eRealFiniteValue P) (g k) (delta k) (t (k + 1)))
    (hinclude : ∀ k, Delta k = g k + gradf (x k) +
      lam • (gradphi (x (k + 1)) - gradphi (x k)))
    (hstop : ∀ k,
      delta k / lam +
        bregman (eRealFiniteValue phi) gradphi (t (k + 1)) (x (k + 1)) +
        (‖t (k + 1)‖ + max ((k : ℝ) + 1) ‖t k‖) * ‖Delta k‖ / lam ≤
      sigma * bregman (eRealFiniteValue phi) gradphi (t (k + 1)) (x k))
    (_hA5 : SourceAlgorithm1A5AlongRun P phi gradf gradphi x lam)
    (hB1 : IsClosed (eRealFiniteDomain phi))
    (hB2 : ∀ v ∈ eRealFiniteDomain phi, ∀ a : ℝ,
      Bornology.IsBounded
        {y : E | y ∈ interior (eRealFiniteDomain phi) ∧
          bregman (eRealFiniteValue phi) gradphi v y ≤ a})
    (hB3 : SourceB3 (eRealFiniteDomain phi)
      (eRealFiniteValue phi) gradphi)
    (hB4 : SourceB4 (eRealFiniteDomain phi)
      (eRealFiniteValue phi) gradphi)
    (htBound : Bornology.IsBounded (Set.range t))
    (w : E) (hwQ : w ∈ Q)
    (hwopt : P w + f w = sInf ((fun v => P v + f v) '' Q)) :
    ∃ z : E, z ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi ∧
      P z + f z = sInf ((fun v => P v + f v) '' Q) ∧
      Filter.Tendsto x Filter.atTop (nhds z) ∧
      Filter.Tendsto t Filter.atTop (nhds z) := by
  exact sourceA1A5B_algorithm1_two_sequences_converge
    P f phi gradf gradphi Q X x t g Delta delta lam L sigma
    hA hlam hsigma hsigmaBound hx ht hcert hinclude hstop
    _hA5 hB1 hB2 hB3 hB4 htBound w
    (hA.Q_optimum_mem_sourceS_of_B1 hB1 hwQ hwopt) hwopt

end FullRelative
