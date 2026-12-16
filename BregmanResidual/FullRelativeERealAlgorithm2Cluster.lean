import BregmanResidual.FullRelativeERealCluster
import BregmanResidual.FullRelativeERealAlgorithm2
/-! Cluster optimality for the original extended-real Algorithm 2 run. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem algorithm2_eReal_optimal_cluster
    (P f phi : E → EReal) (Q X : Set E)
    (gradf gradphi : E → E)
    (x z t g Delta : ℕ → E) (delta theta : ℕ → ℝ)
    (gamma alpha lam L tau sigma : ℝ)
    (hPNoBot : ∀ v, P v ≠ ⊥)
    (hfNoBot : ∀ v, f v ≠ ⊥)
    (hphiNoBot : ∀ v, phi v ≠ ⊥)
    (hPClosed : LowerSemicontinuous P)
    (hfClosed : LowerSemicontinuous f)
    (hPConvex : ERealEpigraphConvex P)
    (hfConvex : ERealEpigraphConvex f)
    (hphiConvex : ERealEpigraphConvex phi)
    (hphif : eRealFiniteDomain phi ⊆ eRealFiniteDomain f)
    (hQ : Q = closure (eRealFiniteDomain phi))
    (hC : RestrictedInertialSmoothnessOn X
      (eRealFiniteDomain P) (eRealFiniteDomain phi)
      (eRealFiniteValue f) (eRealFiniteValue phi)
      gradf gradphi L tau gamma)
    (hv : ∃ v ∈ eRealFiniteDomain P,
      v ∈ interior (eRealFiniteDomain phi))
    (hA4 : (⊥ : EReal) < sInf ((fun v => P v + f v) '' Q))
    (hfGrad : ∀ y ∈ interior (eRealFiniteDomain phi),
      HasFDerivAt (eRealFiniteValue f) (innerSL ℝ (gradf y)) y)
    (hphiGrad : ∀ y ∈ interior (eRealFiniteDomain phi),
      HasFDerivAt (eRealFiniteValue phi) (innerSL ℝ (gradphi y)) y)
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
    (hlam : 0 < lam) (hcoeff : 0 ≤ lam - tau * L - lam * sigma)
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
    (kappa : ℕ → ℕ) (hkappa : StrictMono kappa) (u : E)
    (hu : Filter.Tendsto (fun j => x (kappa j)) Filter.atTop (nhds u)) :
    u ∈ (eRealFiniteDomain P ∩ eRealFiniteDomain f) ∩ Q ∧
      P u + f u = sInf ((fun v => P v + f v) '' Q) := by
  have hPc : ConvexOn ℝ (eRealFiniteDomain P) (eRealFiniteValue P) :=
    eRealEpigraphConvex_finite_rep P hPNoBot hPConvex
  have hphic : ConvexOn ℝ (eRealFiniteDomain phi) (eRealFiniteValue phi) :=
    eRealEpigraphConvex_finite_rep phi hphiNoBot hphiConvex
  have hx : ∀ k, x k ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi :=
    algorithm2_source_x_feasible (eRealFiniteDomain P) (eRealFiniteDomain phi)
      x t theta hPc.1 hphic.1 hx0 ht (fun k => (htheta k).le)
      htheta1 hupdate
  have hobj := algorithm2_eReal_objective_tendsto
    P f phi Q X gradf gradphi x z t g Delta delta theta
    gamma alpha lam L tau sigma hPNoBot hfNoBot hphiNoBot
    hPConvex hfConvex hphiConvex hphif hQ hC hv hA4
    hfGrad hphiGrad hx0 ht hz htheta0 htheta htheta1
    hgamma halpha hupper hdefect hlam hcoeff hupdate hcert hinclude hstop
  exact eReal_optimal_cluster_of_objective_tendsto
    P f phi Q hPNoBot hfNoBot hPClosed hfClosed hphif hQ hA4
    x hx hobj kappa hkappa u hu

end FullRelative
