import BregmanResidual.FullRelativeCertificate
namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E]

/-- An Algorithm 1 certificate accepted by the original partial relative
rule with a zero inclusion residual also passes the new two-point test. -/
theorem algorithm1_old_relative_accepted
    (δ lam Dnext Dstep σ R : ℝ) (t Δ : E)
    (hΔ : Δ = 0)
    (hold : δ / lam + Dnext ≤ σ * Dstep) :
    δ / lam + Dnext + (‖t‖ + R) * ‖Δ‖ / lam ≤
      σ * Dstep := by
  simpa [hΔ] using hold

/-- The same conservativity holds for the original inertial relative
rule, with its source theta exponent and two distinct reported points. -/
theorem algorithm2_old_relative_accepted
    (δ lam Dnext Dstep σ R θ γ : ℝ) (t Δ : E)
    (hΔ : Δ = 0)
    (hold : Dnext + θ ^ (1 - γ) * δ / lam ≤ σ * Dstep) :
    Dnext + θ ^ (1 - γ) *
      (δ + (‖t‖ + R) * ‖Δ‖) / lam ≤ σ * Dstep := by
  simpa [hΔ] using hold

end FullRelative
