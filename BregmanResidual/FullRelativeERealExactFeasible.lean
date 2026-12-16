import BregmanResidual.FullRelativeERealRepresentation
import BregmanResidual.FullRelativeExactSubproblem
/-! Every A5 exact interior minimizer gives a certified accepted source
two-point step. This is per-step achievability, not an inner-solver
termination assertion. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem eReal_source_exact_candidate_algorithm1
    {P phi : E → EReal} {gradphi : E → E}
    {a p gradf : E} {lam sigma R : ℝ}
    (hPNoBot : ∀ v, P v ≠ ⊥)
    (hphiNoBot : ∀ v, phi v ≠ ⊥)
    (hPConvex : ERealEpigraphConvex P)
    (hphiConvex : ERealEpigraphConvex phi)
    (hpP : p ∈ eRealFiniteDomain P)
    (hpI : p ∈ interior (eRealFiniteDomain phi))
    (haI : a ∈ interior (eRealFiniteDomain phi))
    (hmin : ∀ v ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi,
      eRealFiniteValue P p + inner ℝ gradf (p - a) +
        lam * bregman (eRealFiniteValue phi) gradphi p a ≤
      eRealFiniteValue P v + inner ℝ gradf (v - a) +
        lam * bregman (eRealFiniteValue phi) gradphi v a)
    (hphiGrad : ∀ v ∈ interior (eRealFiniteDomain phi),
      HasFDerivAt (eRealFiniteValue phi) (innerSL ℝ (gradphi v)) v)
    (hlam : 0 < lam) (hsigma : 0 ≤ sigma) :
    ∃ g : E,
      IsDeltaSubgradientOn (eRealFiniteDomain P)
        (eRealFiniteValue P) g 0 p ∧
      (0 : E) = g + gradf + lam • (gradphi p - gradphi a) ∧
      (0 : ℝ) / lam +
        bregman (eRealFiniteValue phi) gradphi p p +
        (‖p‖ + R) * ‖(0 : E)‖ / lam ≤
          sigma * bregman (eRealFiniteValue phi) gradphi p a := by
  exact source_exact_candidate_passes_algorithm1
    (eRealEpigraphConvex_finite_rep P hPNoBot hPConvex)
    (eRealEpigraphConvex_finite_rep phi hphiNoBot hphiConvex)
    hpP hpI haI hmin (hphiGrad p hpI) (hphiGrad a haI)
    hlam hsigma

theorem eReal_source_exact_candidate_algorithm2
    {P phi : E → EReal} {gradphi : E → E}
    {a y p gradf : E} {lam theta gamma sigma R : ℝ}
    (hPNoBot : ∀ v, P v ≠ ⊥)
    (hphiNoBot : ∀ v, phi v ≠ ⊥)
    (hPConvex : ERealEpigraphConvex P)
    (hphiConvex : ERealEpigraphConvex phi)
    (hpP : p ∈ eRealFiniteDomain P)
    (hpI : p ∈ interior (eRealFiniteDomain phi))
    (haI : a ∈ interior (eRealFiniteDomain phi))
    (hmin : ∀ v ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi,
      eRealFiniteValue P p + inner ℝ gradf (p - y) +
        (lam * theta ^ (gamma - 1)) *
          bregman (eRealFiniteValue phi) gradphi p a ≤
      eRealFiniteValue P v + inner ℝ gradf (v - y) +
        (lam * theta ^ (gamma - 1)) *
          bregman (eRealFiniteValue phi) gradphi v a)
    (hphiGrad : ∀ v ∈ interior (eRealFiniteDomain phi),
      HasFDerivAt (eRealFiniteValue phi) (innerSL ℝ (gradphi v)) v)
    (hlam : 0 < lam) (htheta : 0 < theta) (hsigma : 0 ≤ sigma) :
    ∃ g : E,
      IsDeltaSubgradientOn (eRealFiniteDomain P)
        (eRealFiniteValue P) g 0 p ∧
      (0 : E) = g + gradf +
        (lam * theta ^ (gamma - 1)) • (gradphi p - gradphi a) ∧
      bregman (eRealFiniteValue phi) gradphi p p +
        theta ^ (1 - gamma) *
          ((0 : ℝ) + (‖p‖ + R) * ‖(0 : E)‖) / lam ≤
          sigma * bregman (eRealFiniteValue phi) gradphi p a := by
  exact source_exact_candidate_passes_algorithm2
    (eRealEpigraphConvex_finite_rep P hPNoBot hPConvex)
    (eRealEpigraphConvex_finite_rep phi hphiNoBot hphiConvex)
    hpP hpI haI hmin (hphiGrad p hpI) (hphiGrad a haI)
    hlam htheta hsigma

end FullRelative
