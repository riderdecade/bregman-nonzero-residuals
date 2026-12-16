import BregmanResidual.FullRelativeERealRepresentation
/-! Exact transport of an attained optimizer between the original
extended-real source objective and the finite-domain representative. -/

namespace FullRelative

variable {E : Type*}

theorem eReal_optimum_iff_finite_representative
    (P f : E → EReal) (Q : Set E)
    (hPNoBot : ∀ x, P x ≠ ⊥)
    (hfNoBot : ∀ x, f x ≠ ⊥)
    (hNonempty : (Q ∩ (eRealFiniteDomain P ∩ eRealFiniteDomain f)).Nonempty)
    (hA4 : (⊥ : EReal) < sInf ((fun x => P x + f x) '' Q))
    (w : E) (hw : w ∈ Q ∩
      (eRealFiniteDomain P ∩ eRealFiniteDomain f)) :
    P w + f w = sInf ((fun x => P x + f x) '' Q) ↔
      eRealFiniteValue P w + eRealFiniteValue f w =
        sInf ((fun x => eRealFiniteValue P x + eRealFiniteValue f x) ''
          (Q ∩ (eRealFiniteDomain P ∩ eRealFiniteDomain f))) := by
  have hstar := eReal_source_inf_Q_eq_finite_of_A4
    P f hPNoBot hfNoBot Q hNonempty hA4
  have hvalue := eRealFiniteObjective_coe
    P f hPNoBot hfNoBot w hw.2
  constructor
  · intro h
    apply EReal.coe_injective
    calc
      ((eRealFiniteValue P w + eRealFiniteValue f w : ℝ) : EReal) =
          P w + f w := hvalue
      _ = sInf ((fun x => P x + f x) '' Q) := h
      _ = _ := hstar
  · intro h
    calc
      P w + f w =
          ((eRealFiniteValue P w + eRealFiniteValue f w : ℝ) : EReal) :=
        hvalue.symm
      _ = _ := congrArg (fun r : ℝ => (r : EReal)) h
      _ = sInf ((fun x => P x + f x) '' Q) := hstar.symm

end FullRelative
