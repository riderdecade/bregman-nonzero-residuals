import BregmanResidual.FullRelativeSourceA1A5Package
import BregmanResidual.FullRelativeERealAlgorithm2
import BregmanResidual.FullRelativeERealNonzeroFeasible
/-! Source A1--A5 plus C for the actual inertial Algorithm 2 run. A5 is
quantified only at the subproblems selected by this run. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def SourceAlgorithm2A5AlongRun
    (P phi : E → EReal) (gradf gradphi : E → E)
    (x z : ℕ → E) (theta : ℕ → ℝ)
    (lam gamma : ℝ) : Prop :=
  ∀ k, ∃! p : E,
    p ∈ eRealFiniteDomain P ∩ interior (eRealFiniteDomain phi) ∧
    ∀ v ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi,
      eRealFiniteValue P p +
        inner ℝ (gradf ((1 - theta k) • x k + theta k • z k))
          (p - ((1 - theta k) • x k + theta k • z k)) +
        (lam * (theta k) ^ (gamma - 1)) *
          bregman (eRealFiniteValue phi) gradphi p (z k) ≤
      eRealFiniteValue P v +
        inner ℝ (gradf ((1 - theta k) • x k + theta k • z k))
          (v - ((1 - theta k) • x k + theta k • z k)) +
        (lam * (theta k) ^ (gamma - 1)) *
          bregman (eRealFiniteValue phi) gradphi v (z k)

theorem sourceA1A5C_algorithm2_convergence_and_nonzero_steps
    (P f phi : E → EReal) (gradf gradphi : E → E)
    (Q X : Set E) (x z t g Delta : ℕ → E)
    (delta theta : ℕ → ℝ)
    (gamma alpha lam L tau sigma : ℝ)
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
    (hlam : 0 < lam) (hsigma : 0 < sigma)
    (hcoeff : 0 ≤ lam - tau * L - lam * sigma)
    (hupdate : ∀ k, x (k + 1) =
      (1 - theta k) • x k + theta k • t (k + 1))
    (hcert : ∀ k, IsDeltaSubgradientOn (eRealFiniteDomain P)
      (eRealFiniteValue P) (g k) (delta k) (t (k + 1)))
    (hinclude : ∀ k, Delta k = g k +
      gradf ((1 - theta k) • x k + theta k • z k) +
      (lam * (theta k) ^ (gamma - 1)) •
        (gradphi (z (k + 1)) - gradphi (z k)))
    (hstop : ∀ k,
      bregman (eRealFiniteValue phi) gradphi (t (k + 1)) (z (k + 1)) +
        (theta k) ^ (1 - gamma) *
          (delta k + (‖t (k + 1)‖ + ((k : ℝ) + 1)) * ‖Delta k‖) / lam ≤
      sigma * bregman (eRealFiniteValue phi) gradphi (t (k + 1)) (z k))
    (hA5 : SourceAlgorithm2A5AlongRun P phi gradf gradphi x z theta lam gamma) :
    Filter.Tendsto (fun k => P (x k) + f (x k)) Filter.atTop
      (nhds (sInf ((fun v => P v + f v) '' Q))) ∧
    ∀ k, ∃ (p b gs residual : E),
      p ∈ eRealFiniteDomain P ∩ interior (eRealFiniteDomain phi) ∧
      b ∈ X ∩ interior (eRealFiniteDomain phi) ∧
      IsDeltaSubgradientOn (eRealFiniteDomain P)
        (eRealFiniteValue P) gs 0 p ∧
      residual = gs +
        gradf ((1 - theta k) • x k + theta k • z k) +
        (lam * (theta k) ^ (gamma - 1)) •
          (gradphi b - gradphi (z k)) ∧
      bregman (eRealFiniteValue phi) gradphi p b +
        (theta k) ^ (1 - gamma) *
          ((0 : ℝ) + (‖p‖ + ((k : ℝ) + 1)) * ‖residual‖) / lam ≤
          sigma * bregman (eRealFiniteValue phi) gradphi p (z k) ∧
      (p ≠ z k → residual ≠ 0) := by
  constructor
  · exact algorithm2_eReal_objective_tendsto
      P f phi Q X gradf gradphi x z t g Delta delta theta
      gamma alpha lam L tau sigma
      hA.p_no_bot hA.f_no_bot hA.a1.essential.no_bot
      hA.p_convex hA.f_convex hA.a1.essential.convex
      hA.phi_domain_in_f hA.a1.constraint hC
      hA.interior_feasible_phi hA.lower hA.f_gradient
      hA.a1.essential.differentiable hx0 ht hz htheta0 htheta
      htheta1 hgamma halpha hupper hdefect hlam hcoeff
      hupdate hcert hinclude hstop
  · intro k
    obtain ⟨p, hp, _⟩ := hA5 k
    by_cases hpz : p = z k
    · obtain ⟨gs, hcertP, hincP, hstopP⟩ :=
        eReal_source_exact_candidate_algorithm2
          hA.p_no_bot hA.a1.essential.no_bot hA.p_convex
          hA.a1.essential.convex hp.1.1 hp.1.2 (hz k).1
          hp.2 hA.a1.essential.differentiable
          hlam (htheta k) hsigma.le (R := ((k : ℝ) + 1))
      refine ⟨p, p, gs, 0, hp.1, ?_, hcertP, hincP, hstopP, ?_⟩
      · exact ⟨hA.x_contains_feasible
          ⟨hp.1.1, interior_subset hp.1.2⟩, hp.1.2⟩
      · intro hne
        exact (hne hpz).elim
    · obtain ⟨epsilon, b, gs, residual, he0, he1, hbeq, hb,
        hbne, hres, hcertP, hincP, hstopP⟩ :=
        eReal_source_nonzero_candidate_algorithm2
          hA.x_convex hA.x_contains_feasible
          hA.p_no_bot hA.a1.essential.no_bot
          hA.p_convex hA.a1.essential.convex hA.a1.strict
          hp.1.1 hp.1.2 (hz k).2 (hz k).1 hpz hp.2
          hA.a1.essential.differentiable hlam (htheta k) hsigma
          (R := ((k : ℝ) + 1))
      exact ⟨p, b, gs, residual, hp.1, hb, hcertP, hincP,
        hstopP, fun _ => hres⟩

end FullRelative
