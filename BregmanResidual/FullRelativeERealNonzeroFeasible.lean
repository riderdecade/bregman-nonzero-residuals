import BregmanResidual.FullRelativeERealRepresentation
import BregmanResidual.FullRelativeNonzeroFeasible
/-! The source extended-real A1/A5 assumptions produce nonzero two-point
certificates through their finite representatives. The exact minimizer is
an explicit per-step A5 premise. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem eReal_source_nonzero_candidate_algorithm1
    {X : Set E} {P phi : E → EReal} {gradphi : E → E}
    {a p gradf : E} {lam R sigma : ℝ}
    (hX : Convex ℝ X)
    (hSX : eRealFiniteDomain P ∩ eRealFiniteDomain phi ⊆ X)
    (hPNoBot : ∀ v, P v ≠ ⊥)
    (hphiNoBot : ∀ v, phi v ≠ ⊥)
    (hPConvex : ERealEpigraphConvex P)
    (hphiConvex : ERealEpigraphConvex phi)
    (hstrict : StrictConvexOn ℝ (interior (eRealFiniteDomain phi))
      (eRealFiniteValue phi))
    (hpP : p ∈ eRealFiniteDomain P)
    (hpI : p ∈ interior (eRealFiniteDomain phi))
    (haX : a ∈ X)
    (haI : a ∈ interior (eRealFiniteDomain phi))
    (hap : p ≠ a)
    (hmin : ∀ v ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi,
      eRealFiniteValue P p + inner ℝ gradf (p - a) +
        lam * bregman (eRealFiniteValue phi) gradphi p a ≤
      eRealFiniteValue P v + inner ℝ gradf (v - a) +
        lam * bregman (eRealFiniteValue phi) gradphi v a)
    (hphiGrad : ∀ v ∈ interior (eRealFiniteDomain phi),
      HasFDerivAt (eRealFiniteValue phi) (innerSL ℝ (gradphi v)) v)
    (hlam : 0 < lam) (hsigma : 0 < sigma) :
    ∃ (epsilon : ℝ) (b g Delta : E),
      0 < epsilon ∧ epsilon < 1 ∧ b = interpolatedPoint p a epsilon ∧
      b ∈ X ∩ interior (eRealFiniteDomain phi) ∧ b ≠ p ∧ Delta ≠ 0 ∧
      IsDeltaSubgradientOn (eRealFiniteDomain P) (eRealFiniteValue P) g 0 p ∧
      Delta = g + gradf + lam • (gradphi b - gradphi a) ∧
      bregman (eRealFiniteValue phi) gradphi p b +
        (‖p‖ + R) * ‖Delta‖ / lam ≤
          sigma * bregman (eRealFiniteValue phi) gradphi p a := by
  exact source_nonzero_candidate_algorithm1_X_of_A1 hX hSX
    (eRealEpigraphConvex_finite_rep P hPNoBot hPConvex)
    (eRealEpigraphConvex_finite_rep phi hphiNoBot hphiConvex)
    hstrict hpP hpI haX haI hap hmin hphiGrad hlam hsigma

theorem eReal_source_nonzero_candidate_algorithm2
    {X : Set E} {P phi : E → EReal} {gradphi : E → E}
    {a y p gradf : E} {lam theta gamma R sigma : ℝ}
    (hX : Convex ℝ X)
    (hSX : eRealFiniteDomain P ∩ eRealFiniteDomain phi ⊆ X)
    (hPNoBot : ∀ v, P v ≠ ⊥)
    (hphiNoBot : ∀ v, phi v ≠ ⊥)
    (hPConvex : ERealEpigraphConvex P)
    (hphiConvex : ERealEpigraphConvex phi)
    (hstrict : StrictConvexOn ℝ (interior (eRealFiniteDomain phi))
      (eRealFiniteValue phi))
    (hpP : p ∈ eRealFiniteDomain P)
    (hpI : p ∈ interior (eRealFiniteDomain phi))
    (haX : a ∈ X)
    (haI : a ∈ interior (eRealFiniteDomain phi))
    (hap : p ≠ a)
    (hmin : ∀ v ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi,
      eRealFiniteValue P p + inner ℝ gradf (p - y) +
        (lam * theta ^ (gamma - 1)) *
          bregman (eRealFiniteValue phi) gradphi p a ≤
      eRealFiniteValue P v + inner ℝ gradf (v - y) +
        (lam * theta ^ (gamma - 1)) *
          bregman (eRealFiniteValue phi) gradphi v a)
    (hphiGrad : ∀ v ∈ interior (eRealFiniteDomain phi),
      HasFDerivAt (eRealFiniteValue phi) (innerSL ℝ (gradphi v)) v)
    (hlam : 0 < lam) (htheta : 0 < theta) (hsigma : 0 < sigma) :
    ∃ (epsilon : ℝ) (b g Delta : E),
      0 < epsilon ∧ epsilon < 1 ∧ b = interpolatedPoint p a epsilon ∧
      b ∈ X ∩ interior (eRealFiniteDomain phi) ∧ b ≠ p ∧ Delta ≠ 0 ∧
      IsDeltaSubgradientOn (eRealFiniteDomain P) (eRealFiniteValue P) g 0 p ∧
      Delta = g + gradf +
        (lam * theta ^ (gamma - 1)) • (gradphi b - gradphi a) ∧
      bregman (eRealFiniteValue phi) gradphi p b +
        theta ^ (1 - gamma) * ((0 : ℝ) + (‖p‖ + R) * ‖Delta‖) / lam ≤
          sigma * bregman (eRealFiniteValue phi) gradphi p a := by
  exact source_nonzero_candidate_algorithm2_X_of_A1 hX hSX
    (eRealEpigraphConvex_finite_rep P hPNoBot hPConvex)
    (eRealEpigraphConvex_finite_rep phi hphiNoBot hphiConvex)
    hstrict hpP hpI haX haI hap hmin hphiGrad hlam htheta hsigma

end FullRelative
