import BregmanResidual.FullRelativeERealRepresentation
import BregmanResidual.FullRelativeExactSubproblem
/-! A1 in the source extended-real model. Essential smoothness is recorded
with its boundary-gradient blow-up condition; the finite representative
gradient is defined on the interior of the effective domain. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a proper closed convex extended-real kernel, essential smoothness
means a nonempty interior effective domain, interior differentiability,
and gradient norm tending to infinity as points from that interior approach
any boundary point. -/
structure SourceEssentiallySmooth (phi : E → EReal) (gradphi : E → E) : Prop where
  no_bot : ∀ x, phi x ≠ ⊥
  closed : LowerSemicontinuous phi
  convex : ERealEpigraphConvex phi
  interior_nonempty : (interior (eRealFiniteDomain phi)).Nonempty
  differentiable : ∀ x ∈ interior (eRealFiniteDomain phi),
    HasFDerivAt (eRealFiniteValue phi) (innerSL ℝ (gradphi x)) x
  boundary_gradient : ∀ b ∈ frontier (interior (eRealFiniteDomain phi)),
    ∀ x : ℕ → E,
      (∀ k, x k ∈ interior (eRealFiniteDomain phi)) →
      Filter.Tendsto x Filter.atTop (nhds b) →
      Filter.Tendsto (fun k => ‖gradphi (x k)‖)
        Filter.atTop Filter.atTop

/-- The full source A1, including strict convexity on the interior and
the identity of the constraint set with the closure of the kernel domain. -/
structure SourceLegendreA1 (phi : E → EReal) (gradphi : E → E)
    (Q : Set E) : Prop where
  essential : SourceEssentiallySmooth phi gradphi
  strict : StrictConvexOn ℝ (interior (eRealFiniteDomain phi))
    (eRealFiniteValue phi)
  constraint : Q = closure (eRealFiniteDomain phi)

theorem SourceLegendreA1.finite_convex
    {phi : E → EReal} {gradphi : E → E} {Q : Set E}
    (hA1 : SourceLegendreA1 phi gradphi Q) :
    ConvexOn ℝ (eRealFiniteDomain phi) (eRealFiniteValue phi) :=
  eRealEpigraphConvex_finite_rep phi hA1.essential.no_bot
    hA1.essential.convex

theorem SourceLegendreA1.interior_gradient
    {phi : E → EReal} {gradphi : E → E} {Q : Set E}
    (hA1 : SourceLegendreA1 phi gradphi Q)
    {x : E} (hx : x ∈ interior (eRealFiniteDomain phi)) :
    HasFDerivAt (eRealFiniteValue phi) (innerSL ℝ (gradphi x)) x :=
  hA1.essential.differentiable x hx

theorem SourceLegendreA1.interior_gradient_injective
    {phi : E → EReal} {gradphi : E → E} {Q : Set E}
    (hA1 : SourceLegendreA1 phi gradphi Q)
    {a b : E} (ha : a ∈ interior (eRealFiniteDomain phi))
    (hb : b ∈ interior (eRealFiniteDomain phi))
    (hgrad : gradphi a = gradphi b) : a = b := by
  by_contra hne
  exact (strict_kernel_grad_injective_at_pair hA1.finite_convex
    hA1.strict ha hb hne (hA1.interior_gradient ha)
    (hA1.interior_gradient hb)) hgrad

end FullRelative
