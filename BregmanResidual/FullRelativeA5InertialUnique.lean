import BregmanResidual.FullRelativeA5Unique
namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A1 strict convexity also makes the exact Algorithm 2 interior
subproblem minimizer unique at every positive momentum weight. -/
theorem eReal_a5_algorithm2_minimizer_unique
    {P phi : E → EReal} {gradphi : E → E}
    (hA1 : SourceLegendreA1 phi gradphi (closure (eRealFiniteDomain phi)))
    (hPNoBot : ∀ v, P v ≠ ⊥)
    (hPConvex : ERealEpigraphConvex P)
    {a y d : E} {lam theta gamma : ℝ}
    (hlam : 0 < lam) (htheta : 0 < theta)
    {p q : E}
    (hp : p ∈ eRealFiniteDomain P ∩ interior (eRealFiniteDomain phi))
    (hq : q ∈ eRealFiniteDomain P ∩ interior (eRealFiniteDomain phi))
    (hminp : ∀ v ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi,
      eRealFiniteValue P p + inner ℝ d (p - y) +
        (lam * theta ^ (gamma - 1)) *
          bregman (eRealFiniteValue phi) gradphi p a ≤
      eRealFiniteValue P v + inner ℝ d (v - y) +
        (lam * theta ^ (gamma - 1)) *
          bregman (eRealFiniteValue phi) gradphi v a)
    (hminq : ∀ v ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi,
      eRealFiniteValue P q + inner ℝ d (q - y) +
        (lam * theta ^ (gamma - 1)) *
          bregman (eRealFiniteValue phi) gradphi q a ≤
      eRealFiniteValue P v + inner ℝ d (v - y) +
        (lam * theta ^ (gamma - 1)) *
          bregman (eRealFiniteValue phi) gradphi v a) : p = q := by
  have hc : 0 < lam * theta ^ (gamma - 1) :=
    mul_pos hlam (Real.rpow_pos_of_pos htheta _)
  exact a5_interior_minimizer_unique
    (eRealFiniteDomain P) (eRealFiniteDomain phi)
    (eRealFiniteValue P) (eRealFiniteValue phi) gradphi
    a y d (lam * theta ^ (gamma - 1)) hc
    (eRealEpigraphConvex_finite_rep P hPNoBot hPConvex)
    hA1.finite_convex hA1.strict hp hq hminp hminq

end FullRelative
