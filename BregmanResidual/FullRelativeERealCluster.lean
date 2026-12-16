import BregmanResidual.FullRelativeERealAlgorithm2
import BregmanResidual.FullRelativeInertialCluster
/-! Cluster optimality for any source feasible sequence whose original
extended-real objective converges to its finite source infimum. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem eReal_optimal_cluster_of_objective_tendsto
    (P f φ : E → EReal) (Q : Set E)
    (hPNoBot : ∀ v, P v ≠ ⊥)
    (hfNoBot : ∀ v, f v ≠ ⊥)
    (hPClosed : LowerSemicontinuous P)
    (hfClosed : LowerSemicontinuous f)
    (hφf : eRealFiniteDomain φ ⊆ eRealFiniteDomain f)
    (hQ : Q = closure (eRealFiniteDomain φ))
    (hA4 : (⊥ : EReal) < sInf ((fun v => P v + f v) '' Q))
    (x : ℕ → E)
    (hx : ∀ k, x k ∈ eRealFiniteDomain P ∩ eRealFiniteDomain φ)
    (hobj : Filter.Tendsto (fun k => P (x k) + f (x k))
      Filter.atTop (nhds (sInf ((fun v => P v + f v) '' Q))))
    (κ : ℕ → ℕ) (hκ : StrictMono κ) (u : E)
    (hu : Filter.Tendsto (fun j => x (κ j)) Filter.atTop (nhds u)) :
    u ∈ (eRealFiniteDomain P ∩ eRealFiniteDomain f) ∩ Q ∧
      P u + f u = sInf ((fun v => P v + f v) '' Q) := by
  let domP := eRealFiniteDomain P
  let domf := eRealFiniteDomain f
  let domφ := eRealFiniteDomain φ
  let Preal := eRealFiniteValue P
  let freal := eRealFiniteValue f
  have hA4' : (⊥ : EReal) <
      sInf ((fun v => P v + f v) '' closure domφ) := by
    simpa only [hQ] using hA4
  have hNonempty :
      (closure domφ ∩ (domP ∩ domf)).Nonempty :=
    ⟨x 0, subset_closure (hx 0).2, (hx 0).1, hφf (hx 0).2⟩
  have hFstar := eReal_source_inf_Q_eq_finite_of_A4
    P f hPNoBot hfNoBot (closure domφ) hNonempty hA4'
  have hBound := eReal_source_lower_bound_of_inf_gt_bot
    (fun v => P v + f v) (closure domφ) hA4'
  have hbelow : BddBelow
      ((fun v => Preal v + freal v) ''
        ((domP ∩ domf) ∩ closure domφ)) := by
    obtain ⟨b, hb⟩ := hBound
    refine ⟨b, ?_⟩
    rintro v ⟨y, hy, rfl⟩
    have heq := eRealFiniteObjective_coe P f hPNoBot hfNoBot y hy.1
    have hh := hb y hy.2
    rw [← heq] at hh
    exact EReal.coe_le_coe_iff.mp hh
  have hset :
      (closure domφ ∩ (domP ∩ domf)) =
        ((domP ∩ domf) ∩ closure domφ) := Set.inter_comm _ _
  rw [hset] at hFstar
  have hstarEq :
      ((sInf ((fun v => Preal v + freal v) ''
        ((domP ∩ domf) ∩ closure domφ)) : ℝ) : EReal) =
        sInf ((fun v => P v + f v) '' Q) := by
    rw [hQ]
    exact hFstar.symm
  have hobjReal : Filter.Tendsto
      (fun k => Preal (x k) + freal (x k)) Filter.atTop
      (nhds (sInf ((fun v => Preal v + freal v) ''
        ((domP ∩ domf) ∩ closure domφ)))) := by
    have hfinite : sInf ((fun v => P v + f v) '' Q) ≠ ⊤ := by
      rw [← hstarEq]
      exact EReal.coe_ne_top _
    have htemp := (EReal.tendsto_toReal hfinite hA4.ne').comp hobj
    have hvalue (k : ℕ) :
        (P (x k) + f (x k)).toReal = Preal (x k) + freal (x k) := by
      rw [← eRealFiniteObjective_coe P f hPNoBot hfNoBot (x k)
        ⟨(hx k).1, hφf (hx k).2⟩]
      change ((↑(eRealFiniteValue P (x k) + eRealFiniteValue f (x k)) : EReal).toReal) =
        eRealFiniteValue P (x k) + eRealFiniteValue f (x k)
      exact EReal.toReal_coe _
    simpa only [← hstarEq, EReal.toReal_coe,
      hvalue, Function.comp_def] using htemp
  have hreal := source_optimal_cluster_of_closed_summands
    domP domf domφ Preal freal
    (eRealFiniteValue_lsc P hPNoBot hPClosed)
    (eRealFiniteValue_lsc f hfNoBot hfClosed)
    hφf hbelow x hx hobjReal κ hκ u hu
  refine ⟨?_, ?_⟩
  · simpa only [hQ] using hreal.1
  have hvalue := eRealFiniteObjective_coe P f hPNoBot hfNoBot u hreal.1.1
  calc
    P u + f u = ((Preal u + freal u : ℝ) : EReal) := hvalue.symm
    _ = _ := congrArg (fun r : ℝ => (r : EReal)) hreal.2
    _ = sInf ((fun v => P v + f v) '' Q) := hstarEq

end FullRelative
