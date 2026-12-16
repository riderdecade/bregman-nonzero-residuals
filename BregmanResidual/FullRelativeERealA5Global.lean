import BregmanResidual.FullRelativeA5GlobalUnique
namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem eReal_a5_global_minimizer_unique
    {P phi : E → EReal} {gradphi : E → E} {Q : Set E}
    (hA1 : SourceLegendreA1 phi gradphi Q)
    (hPNoBot : ∀ v, P v ≠ ⊥)
    (hPConvex : ERealEpigraphConvex P)
    {a y d : E} {c : ℝ} (hc : 0 < c)
    {p q : E}
    (hp : p ∈ eRealFiniteDomain P ∩ interior (eRealFiniteDomain phi))
    (hq : q ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi)
    (hminp : ∀ v ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi,
      eRealFiniteValue P p + inner ℝ d (p - y) +
        c * bregman (eRealFiniteValue phi) gradphi p a ≤
      eRealFiniteValue P v + inner ℝ d (v - y) +
        c * bregman (eRealFiniteValue phi) gradphi v a)
    (hminq : ∀ v ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi,
      eRealFiniteValue P q + inner ℝ d (q - y) +
        c * bregman (eRealFiniteValue phi) gradphi q a ≤
      eRealFiniteValue P v + inner ℝ d (v - y) +
        c * bregman (eRealFiniteValue phi) gradphi v a) : p = q := by
  exact a5_global_minimizer_unique
    (eRealFiniteDomain P) (eRealFiniteDomain phi)
    (eRealFiniteValue P) (eRealFiniteValue phi) gradphi
    a y d c hc
    (eRealEpigraphConvex_finite_rep P hPNoBot hPConvex)
    hA1.finite_convex hA1.strict hp hq hminp hminq

theorem eReal_a5_algorithm1_global_unique
    {P phi : E → EReal} {gradphi : E → E} {Q : Set E}
    (hA1 : SourceLegendreA1 phi gradphi Q)
    (hPNoBot : ∀ v, P v ≠ ⊥)
    (hPConvex : ERealEpigraphConvex P)
    {a d : E} {lam : ℝ} (hlam : 0 < lam)
    {p q : E}
    (hp : p ∈ eRealFiniteDomain P ∩ interior (eRealFiniteDomain phi))
    (hq : q ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi)
    (hminp : ∀ v ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi,
      eRealFiniteValue P p + inner ℝ d (p - a) +
        lam * bregman (eRealFiniteValue phi) gradphi p a ≤
      eRealFiniteValue P v + inner ℝ d (v - a) +
        lam * bregman (eRealFiniteValue phi) gradphi v a)
    (hminq : ∀ v ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi,
      eRealFiniteValue P q + inner ℝ d (q - a) +
        lam * bregman (eRealFiniteValue phi) gradphi q a ≤
      eRealFiniteValue P v + inner ℝ d (v - a) +
        lam * bregman (eRealFiniteValue phi) gradphi v a) : p = q := by
  exact eReal_a5_global_minimizer_unique hA1 hPNoBot hPConvex
    hlam hp hq hminp hminq

theorem eReal_a5_algorithm2_global_unique
    {P phi : E → EReal} {gradphi : E → E} {Q : Set E}
    (hA1 : SourceLegendreA1 phi gradphi Q)
    (hPNoBot : ∀ v, P v ≠ ⊥)
    (hPConvex : ERealEpigraphConvex P)
    {a y d : E} {lam theta gamma : ℝ}
    (hlam : 0 < lam) (htheta : 0 < theta)
    {p q : E}
    (hp : p ∈ eRealFiniteDomain P ∩ interior (eRealFiniteDomain phi))
    (hq : q ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi)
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
  exact eReal_a5_global_minimizer_unique hA1 hPNoBot hPConvex
    (mul_pos hlam (Real.rpow_pos_of_pos htheta _)) hp hq hminp hminq

end FullRelative
