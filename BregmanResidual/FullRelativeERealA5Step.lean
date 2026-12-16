import BregmanResidual.FullRelativeERealExactFeasible
import BregmanResidual.FullRelativeERealNonzeroFeasible
/-! Source A5 makes the strengthened Algorithm 1 stopping rule achievable
at each state. At every nonstationary exact subproblem, the selected
certificate has a genuinely nonzero inclusion residual. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem eReal_algorithm1_step_of_A5
    {X : Set E} {P phi : E → EReal} {gradphi : E → E}
    {a gradf : E} {lam R sigma : ℝ}
    (hX : Convex ℝ X)
    (hSX : eRealFiniteDomain P ∩ eRealFiniteDomain phi ⊆ X)
    (hPNoBot : ∀ v, P v ≠ ⊥)
    (hphiNoBot : ∀ v, phi v ≠ ⊥)
    (hPConvex : ERealEpigraphConvex P)
    (hphiConvex : ERealEpigraphConvex phi)
    (hstrict : StrictConvexOn ℝ (interior (eRealFiniteDomain phi))
      (eRealFiniteValue phi))
    (ha : a ∈ X ∩ interior (eRealFiniteDomain phi))
    (hA5 : ∃ p ∈ eRealFiniteDomain P ∩
        interior (eRealFiniteDomain phi),
      ∀ v ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi,
        eRealFiniteValue P p + inner ℝ gradf (p - a) +
          lam * bregman (eRealFiniteValue phi) gradphi p a ≤
        eRealFiniteValue P v + inner ℝ gradf (v - a) +
          lam * bregman (eRealFiniteValue phi) gradphi v a)
    (hphiGrad : ∀ v ∈ interior (eRealFiniteDomain phi),
      HasFDerivAt (eRealFiniteValue phi) (innerSL ℝ (gradphi v)) v)
    (hlam : 0 < lam) (hsigma : 0 < sigma) :
    ∃ (p b g Delta : E),
      p ∈ eRealFiniteDomain P ∩ interior (eRealFiniteDomain phi) ∧
      b ∈ X ∩ interior (eRealFiniteDomain phi) ∧
      IsDeltaSubgradientOn (eRealFiniteDomain P)
        (eRealFiniteValue P) g 0 p ∧
      Delta = g + gradf + lam • (gradphi b - gradphi a) ∧
      (0 : ℝ) / lam +
        bregman (eRealFiniteValue phi) gradphi p b +
        (‖p‖ + R) * ‖Delta‖ / lam ≤
          sigma * bregman (eRealFiniteValue phi) gradphi p a ∧
      (p ≠ a → Delta ≠ 0) := by
  obtain ⟨p, hp, hmin⟩ := hA5
  by_cases hpa : p = a
  · obtain ⟨g, hg, hinc, hstop⟩ := eReal_source_exact_candidate_algorithm1
      hPNoBot hphiNoBot hPConvex hphiConvex
      hp.1 hp.2 ha.2 hmin hphiGrad hlam hsigma.le (R := R)
    refine ⟨p, p, g, 0, hp, ?_, hg, hinc, hstop, ?_⟩
    · exact ⟨hSX ⟨hp.1, interior_subset hp.2⟩, hp.2⟩
    · intro hne
      exact (hne hpa).elim
  · obtain ⟨epsilon, b, g, Delta, he0, he1, hbeq, hb, hbne,
      hDelta, hg, hinc, hstop⟩ :=
      eReal_source_nonzero_candidate_algorithm1
        hX hSX hPNoBot hphiNoBot hPConvex hphiConvex
        hstrict hp.1 hp.2 ha.1 ha.2 hpa hmin hphiGrad
        hlam hsigma (R := R)
    refine ⟨p, b, g, Delta, hp, hb, hg, hinc, ?_, ?_⟩
    · simpa only [zero_div, zero_add] using hstop
    · intro _
      exact hDelta

end FullRelative
