import BregmanResidual.FullRelativeSourceAlgorithm2Package
namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem sourceA1A5C_algorithm2_zero_relative_convergence
    (P f phi : E → EReal) (gradf gradphi : E → E)
    (Q X : Set E) (x z t g Delta : ℕ → E)
    (delta theta : ℕ → ℝ)
    (gamma alpha lam L tau : ℝ)
    (hA : SourceProblemA1A4 P f phi gradf gradphi Q X L)
    (hC : RestrictedInertialSmoothnessOn X
      (eRealFiniteDomain P) (eRealFiniteDomain phi)
      (eRealFiniteValue f) (eRealFiniteValue phi)
      gradf gradphi L tau gamma)
    (hx0 : x 0 ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi)
    (ht : ∀ k, t (k + 1) ∈
      eRealFiniteDomain P ∩ eRealFiniteDomain phi)
    (hz : ∀ k, z k ∈ interior (eRealFiniteDomain phi) ∩ X)
    (htheta0 : theta 0 = 1) (htheta : ∀ k, 0 < theta k)
    (htheta1 : ∀ k, theta k ≤ 1) (hgamma : 1 ≤ gamma)
    (halpha : gamma + 1 ≤ alpha)
    (hupper : ∀ k, 1 ≤ k →
      theta k ≤ (alpha - 1) / ((k : ℝ) + alpha - 1))
    (hdefect : ∀ k, 0 ≤ momentumDefect theta gamma k)
    (hlam : 0 < lam)
    (hcoeff : 0 ≤ lam - tau * L)
    (hupdate : ∀ k, x (k + 1) =
      (1 - theta k) • x k + theta k • t (k + 1))
    (hcert : ∀ k, IsDeltaSubgradientOn (eRealFiniteDomain P)
      (eRealFiniteValue P) (g k) (delta k) (t (k + 1)))
    (hinclude : ∀ k, Delta k = g k +
      gradf ((1 - theta k) • x k + theta k • z k) +
      (lam * (theta k) ^ (gamma - 1)) •
        (gradphi (z (k + 1)) - gradphi (z k)))
    (hDelta0 : ∀ k, Delta k = 0)
    (hstop0 : ∀ k,
      bregman (eRealFiniteValue phi) gradphi (t (k + 1)) (z (k + 1)) +
        (theta k) ^ (1 - gamma) * delta k / lam ≤ 0)
    (hA5 : SourceAlgorithm2A5AlongRun P phi gradf gradphi x z theta lam gamma) :
    Filter.Tendsto (fun k => P (x k) + f (x k)) Filter.atTop
      (nhds (sInf ((fun v => P v + f v) '' Q))) := by
  exact algorithm2_eReal_objective_tendsto
    P f phi Q X gradf gradphi x z t g Delta delta theta
    gamma alpha lam L tau 0
    hA.p_no_bot hA.f_no_bot hA.a1.essential.no_bot
    hA.p_convex hA.f_convex hA.a1.essential.convex
    hA.phi_domain_in_f hA.a1.constraint hC
    hA.interior_feasible_phi hA.lower hA.f_gradient
    hA.a1.essential.differentiable hx0 ht hz htheta0 htheta
    htheta1 hgamma halpha hupper hdefect hlam
    (by simpa only [mul_zero, sub_zero] using hcoeff)
    hupdate hcert hinclude
    (by
      intro k
      simpa only [hDelta0 k, norm_zero, mul_zero, add_zero, zero_mul]
        using hstop0 k)

end FullRelative
