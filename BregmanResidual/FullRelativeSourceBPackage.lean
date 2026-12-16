import BregmanResidual.FullRelativeSourceA1A5Package
import BregmanResidual.FullRelativeERealBConvergence
namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Both original Algorithm 1 sequences converge under source A1--A5,
B1--B4, bounded reported points, and an attained optimum. -/
theorem sourceA1A5B_algorithm1_two_sequences_converge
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
    (w : E) (hw : w ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi)
    (hwopt : P w + f w = sInf ((fun v => P v + f v) '' Q)) :
    ∃ z : E, z ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi ∧
      P z + f z = sInf ((fun v => P v + f v) '' Q) ∧
      Filter.Tendsto x Filter.atTop (nhds z) ∧
      Filter.Tendsto t Filter.atTop (nhds z) := by
  have hc : 0 < lam - L - lam * sigma := by
    have hh := (lt_div_iff₀ hlam).mp hsigmaBound
    nlinarith
  exact algorithm1_eReal_two_sequences_converge_of_B
    P f phi Q X gradf gradphi x t g Delta delta
    lam L sigma hlam hc hA.p_no_bot hA.f_no_bot
    hA.a1.essential.no_bot hA.p_closed hA.f_closed
    hA.f_convex hA.a1.essential.convex hA.phi_domain_in_f
    hA.a1.constraint hA.x_contains_feasible hA.lower
    hA.f_gradient hA.a1.essential.differentiable
    hx ht hcert hA.relative_smooth hinclude hstop
    hB1 hB2 hB3 hB4 htBound w
    ⟨⟨hw.1, hA.phi_domain_in_f hw.2⟩,
      by rw [hA.a1.constraint]; exact subset_closure hw.2⟩
    hwopt

end FullRelative
