import BregmanResidual.FullRelativeSourceA1
import BregmanResidual.FullRelativeERealAlgorithm1Cases
import BregmanResidual.FullRelativeERealA5Step
/-! Source A1--A5, with A5 quantified along the selected Algorithm 1 run.
The theorem packages original extended-real convergence and per-step
availability of a nonzero two-point residual at every nonstationary exact
subproblem. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

structure SourceProblemA1A4 (P f phi : E → EReal)
    (gradf gradphi : E → E) (Q X : Set E) (L : ℝ) : Prop where
  a1 : SourceLegendreA1 phi gradphi Q
  p_no_bot : ∀ v, P v ≠ ⊥
  p_closed : LowerSemicontinuous P
  p_convex : ERealEpigraphConvex P
  p_interior_feasible : ∃ v ∈ eRealFiniteDomain P, v ∈ interior Q
  f_no_bot : ∀ v, f v ≠ ⊥
  f_closed : LowerSemicontinuous f
  f_convex : ERealEpigraphConvex f
  phi_domain_in_f : eRealFiniteDomain phi ⊆ eRealFiniteDomain f
  f_gradient : ∀ v ∈ interior (eRealFiniteDomain phi),
    HasFDerivAt (eRealFiniteValue f) (innerSL ℝ (gradf v)) v
  x_closed : IsClosed X
  x_convex : Convex ℝ X
  x_contains_feasible : eRealFiniteDomain P ∩ eRealFiniteDomain phi ⊆ X
  L_nonneg : 0 ≤ L
  relative_smooth : RestrictedRelativeSmoothnessOn X (eRealFiniteDomain phi)
    (eRealFiniteValue f) (eRealFiniteValue phi) gradf gradphi L
  lower : (⊥ : EReal) < sInf ((fun v => P v + f v) '' Q)

theorem SourceProblemA1A4.interior_feasible_phi
    {P f phi : E → EReal} {gradf gradphi : E → E}
    {Q X : Set E} {L : ℝ}
    (hA : SourceProblemA1A4 P f phi gradf gradphi Q X L) :
    ∃ v ∈ eRealFiniteDomain P,
      v ∈ interior (eRealFiniteDomain phi) := by
  obtain ⟨v, hvP, hvQ⟩ := hA.p_interior_feasible
  have hconv := hA.a1.finite_convex.1
  have hinterior : interior (closure (eRealFiniteDomain phi)) =
      interior (eRealFiniteDomain phi) :=
    hconv.interior_closure_eq_interior_of_nonempty_interior
      hA.a1.essential.interior_nonempty
  exact ⟨v, hvP, by simpa only [hA.a1.constraint, hinterior] using hvQ⟩

/-- The literal along-run A5: at each selected base point, that step's
source subproblem has a unique minimizer in the kernel interior. -/
def SourceAlgorithm1A5AlongRun
    (P phi : E → EReal) (gradf gradphi : E → E)
    (x : ℕ → E) (lam : ℝ) : Prop :=
  ∀ k, ∃! p : E,
    p ∈ eRealFiniteDomain P ∩ interior (eRealFiniteDomain phi) ∧
    ∀ v ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi,
      eRealFiniteValue P p + inner ℝ (gradf (x k)) (p - x k) +
        lam * bregman (eRealFiniteValue phi) gradphi p (x k) ≤
      eRealFiniteValue P v + inner ℝ (gradf (x k)) (v - x k) +
        lam * bregman (eRealFiniteValue phi) gradphi v (x k)

/-- The original-model result under A1--A5 and the three source
Algorithm 1 convergence alternatives. A5 is along this very run and
supplies an accepted candidate with nonzero residual whenever its exact
minimizer is different from the current base point. -/
theorem sourceA1A5_algorithm1_convergence_and_nonzero_steps
    (P f phi : E → EReal) (gradf gradphi : E → E)
    (Q X : Set E) (x t g Delta : ℕ → E) (delta : ℕ → ℝ)
    (lam L sigma : ℝ)
    (hA : SourceProblemA1A4 P f phi gradf gradphi Q X L)
    (hlam : 0 < lam) (hsigma : 0 < sigma)
    (hsigmaBound : sigma < (lam - L) / lam)
    (hx : ∀ k, x k ∈ X ∩ interior (eRealFiniteDomain phi))
    (ht0 : t 0 ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi)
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
    (hA5 : SourceAlgorithm1A5AlongRun P phi gradf gradphi x lam)
    (hbranch :
      (∃ w ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi,
        P w + f w = sInf ((fun v => P v + f v) '' Q)) ∨
      sigma ≤ (lam - L) / (2 * lam) ∨
      Filter.Tendsto (fun n : ℕ => Finset.sum (Finset.Ico 0 (n + 1))
        (fun k => (k : ℝ) *
          bregman (eRealFiniteValue phi) gradphi
            (t (k + 1)) (x (k + 1))) / ((n + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (0 : ℝ))) :
    Filter.Tendsto (fun k => P (t k) + f (t k)) Filter.atTop
      (nhds (sInf ((fun v => P v + f v) '' Q))) ∧
    ∀ k, ∃ (p b gs residual : E),
      p ∈ eRealFiniteDomain P ∩ interior (eRealFiniteDomain phi) ∧
      b ∈ X ∩ interior (eRealFiniteDomain phi) ∧
      IsDeltaSubgradientOn (eRealFiniteDomain P)
        (eRealFiniteValue P) gs 0 p ∧
      residual = gs + gradf (x k) +
        lam • (gradphi b - gradphi (x k)) ∧
      (0 : ℝ) / lam +
        bregman (eRealFiniteValue phi) gradphi p b +
        (‖p‖ + max ((k : ℝ) + 1) ‖t k‖) * ‖residual‖ / lam ≤
          sigma * bregman (eRealFiniteValue phi) gradphi p (x k) ∧
      (p ≠ x k → residual ≠ 0) := by
  have hv := hA.interior_feasible_phi
  constructor
  · exact algorithm1_eReal_last_objective_by_cases
      P f phi Q X gradf gradphi x t g Delta delta
      lam L sigma hlam hsigma hsigmaBound
      hA.p_no_bot hA.f_no_bot hA.a1.essential.no_bot
      hA.p_convex hA.f_convex hA.a1.essential.convex
      hA.phi_domain_in_f hA.a1.constraint hA.x_contains_feasible
      hv.choose hv.choose_spec.1 hv.choose_spec.2 hA.lower
      hA.f_gradient hA.a1.essential.differentiable
      hx ht0 ht hcert hA.relative_smooth hinclude hstop hbranch
  · intro k
    obtain ⟨p, hp, _⟩ := hA5 k
    exact eReal_algorithm1_step_of_A5 hA.x_convex
      hA.x_contains_feasible hA.p_no_bot hA.a1.essential.no_bot
      hA.p_convex hA.a1.essential.convex hA.a1.strict
      (hx k) ⟨p, hp.1, hp.2⟩ hA.a1.essential.differentiable
      hlam hsigma (R := max ((k : ℝ) + 1) ‖t k‖)

end FullRelative
