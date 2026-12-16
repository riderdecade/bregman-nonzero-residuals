import BregmanResidual.FullRelativeERealOptimum
import BregmanResidual.FullRelativeSmallSigmaSource
/-! The small-tolerance Algorithm 1 little-o rate for the original
extended-real objective, with source Q. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem algorithm1_eReal_small_sigma_little_o
    (P f phi : E → EReal) (Q X : Set E)
    (gradf gradphi : E → E)
    (x t g Delta : ℕ → E) (delta : ℕ → ℝ)
    (lam L sigma : ℝ) (hlam : 0 < lam)
    (hsigma : 0 < sigma) (hsigmaSmall : sigma ≤ (lam - L) / (2 * lam))
    (hPNoBot : ∀ z, P z ≠ ⊥)
    (hfNoBot : ∀ z, f z ≠ ⊥)
    (hphiNoBot : ∀ z, phi z ≠ ⊥)
    (hPConvex : ERealEpigraphConvex P)
    (hfConvex : ERealEpigraphConvex f)
    (hphiConvex : ERealEpigraphConvex phi)
    (hphif : eRealFiniteDomain phi ⊆ eRealFiniteDomain f)
    (hQ : Q = closure (eRealFiniteDomain phi))
    (hSX : eRealFiniteDomain P ∩ eRealFiniteDomain phi ⊆ X)
    (hA4 : (⊥ : EReal) < sInf ((fun z => P z + f z) '' Q))
    (hfGrad : ∀ a ∈ interior (eRealFiniteDomain phi),
      HasFDerivAt (eRealFiniteValue f) (innerSL ℝ (gradf a)) a)
    (hphiGrad : ∀ a ∈ interior (eRealFiniteDomain phi),
      HasFDerivAt (eRealFiniteValue phi) (innerSL ℝ (gradphi a)) a)
    (hxXI : ∀ k, x k ∈ X ∩ interior (eRealFiniteDomain phi))
    (htS : ∀ k, t (k + 1) ∈
      eRealFiniteDomain P ∩ eRealFiniteDomain phi)
    (hcert : ∀ k, IsDeltaSubgradientOn (eRealFiniteDomain P)
      (eRealFiniteValue P) (g k) (delta k) (t (k + 1)))
    (hsmooth : RestrictedRelativeSmoothnessOn X (eRealFiniteDomain phi)
      (eRealFiniteValue f) (eRealFiniteValue phi) gradf gradphi L)
    (hinclude : ∀ k,
      Delta k = g k + gradf (x k) +
        lam • (gradphi (x (k + 1)) - gradphi (x k)))
    (hstop : ∀ k,
      delta k / lam +
        bregman (eRealFiniteValue phi) gradphi (t (k + 1)) (x (k + 1)) +
        (‖t (k + 1)‖ + max ((k : ℝ) + 1) ‖t k‖) * ‖Delta k‖ / lam ≤
      sigma * bregman (eRealFiniteValue phi) gradphi (t (k + 1)) (x k))
    (w : E) (hw : w ∈ eRealFiniteDomain P ∩ eRealFiniteDomain phi)
    (hwopt : P w + f w = sInf ((fun z => P z + f z) '' Q)) :
    Filter.Tendsto (fun n => (n + 1 : ℕ) *
      ((P (t (n + 1)) + f (t (n + 1))).toReal -
        (sInf ((fun z => P z + f z) '' Q)).toReal))
      Filter.atTop (nhds (0 : ℝ)) := by
  let domP := eRealFiniteDomain P
  let domf := eRealFiniteDomain f
  let domphi := eRealFiniteDomain phi
  let Preal := eRealFiniteValue P
  let freal := eRealFiniteValue f
  let phireal := eRealFiniteValue phi
  have hPc : ConvexOn ℝ domP Preal :=
    eRealEpigraphConvex_finite_rep P hPNoBot hPConvex
  have hfc : ConvexOn ℝ domf freal :=
    eRealEpigraphConvex_finite_rep f hfNoBot hfConvex
  have hphic : ConvexOn ℝ domphi phireal :=
    eRealEpigraphConvex_finite_rep phi hphiNoBot hphiConvex
  have hA4' : (⊥ : EReal) <
      sInf ((fun z => P z + f z) '' closure domphi) := by
    simpa only [hQ] using hA4
  have hNonempty :
      (closure domphi ∩ (domP ∩ domf)).Nonempty :=
    ⟨w, subset_closure hw.2, hw.1, hphif hw.2⟩
  have hFstar := eReal_source_inf_Q_eq_finite_of_A4
    P f hPNoBot hfNoBot (closure domphi) hNonempty hA4'
  have hBound := eReal_source_lower_bound_of_inf_gt_bot
    (fun z => P z + f z) (closure domphi) hA4'
  have hbelow : BddBelow
      ((fun z => Preal z + freal z) ''
        ((domP ∩ domf) ∩ closure domphi)) := by
    obtain ⟨b, hb⟩ := hBound
    refine ⟨b, ?_⟩
    rintro v ⟨y, hy, rfl⟩
    have heq := eRealFiniteObjective_coe P f hPNoBot hfNoBot y hy.1
    have hh := hb y hy.2
    rw [← heq] at hh
    exact EReal.coe_le_coe_iff.mp hh
  have hset :
      (closure domphi ∩ (domP ∩ domf)) =
        ((domP ∩ domf) ∩ closure domphi) := Set.inter_comm _ _
  rw [hset] at hFstar
  have hwoptReal : Preal w + freal w =
      sInf ((fun z => Preal z + freal z) ''
        ((domP ∩ domf) ∩ closure domphi)) := by
    have hh := (eReal_optimum_iff_finite_representative
      P f (closure domphi) hPNoBot hfNoBot hNonempty hA4'
      w ⟨subset_closure hw.2, hw.1, hphif hw.2⟩).mp
      (by simpa only [hQ] using hwopt)
    change Preal w + freal w =
      sInf ((fun z => Preal z + freal z) ''
        (closure domphi ∩ (domP ∩ domf))) at hh
    rw [hset] at hh
    exact hh
  have hrate := algorithm1_source_small_sigma_little_o
    domP domphi domf X Preal freal phireal gradf gradphi
    x t g Delta delta lam L sigma hlam hsigma hsigmaSmall hphif
    hPc hfc hphic hfGrad hphiGrad hSX hbelow hxXI htS hcert
    hsmooth hinclude hstop w hw hwoptReal
  have hstarEq :
      ((sInf ((fun z => Preal z + freal z) ''
        ((domP ∩ domf) ∩ closure domphi)) : ℝ) : EReal) =
        sInf ((fun z => P z + f z) '' Q) := by
    rw [hQ]
    exact hFstar.symm
  have hfunEq :
      (fun n => (n + 1 : ℕ) *
        ((Preal (t (n + 1)) + freal (t (n + 1))) -
          sInf ((fun z => Preal z + freal z) ''
            ((domP ∩ domf) ∩ closure domphi)))) =
      (fun n => (n + 1 : ℕ) *
        ((P (t (n + 1)) + f (t (n + 1))).toReal -
          (sInf ((fun z => P z + f z) '' Q)).toReal)) := by
    funext n
    have hvalue := eRealFiniteObjective_coe P f hPNoBot hfNoBot
      (t (n + 1)) ⟨(htS n).1, hphif (htS n).2⟩
    dsimp only [Preal, freal]
    simp only [← hvalue, ← hstarEq, EReal.toReal_coe]
    rfl
  rw [hfunEq] at hrate
  exact hrate

end FullRelative
