import BregmanResidual.FullRelativeClosedObjective
/-!
Representation of proper extended-real source functions by real values on
their finite domains. No value of the representative outside its domain is
used in a source convergence statement.
-/

namespace FullRelative

variable {E : Type*}

theorem eReal_sInf_coe_of_bddBelow (A : Set ℝ)
    (hA : A.Nonempty) (hAb : BddBelow A) :
    sInf (((fun a : ℝ => (a : EReal)) '' A)) = ((sInf A : ℝ) : EReal) := by
  let B : Set EReal := (fun a : ℝ => (a : EReal)) '' A
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hAb
  have hB : B.Nonempty := ⟨(a : EReal), a, ha, rfl⟩
  have hlower : (b : EReal) ≤ sInf B := by
    apply le_sInf
    rintro z ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hb hx)
  have hupper : sInf B ≤ (a : EReal) := sInf_le ⟨a, ha, rfl⟩
  have hnotbot : sInf B ≠ ⊥ := by
    intro hbot
    rw [hbot] at hlower
    exact (not_le_of_gt (EReal.bot_lt_coe b)) hlower
  have hnottop : sInf B ≠ ⊤ := by
    intro htop
    rw [htop] at hupper
    exact (not_le_of_gt (EReal.coe_lt_top a)) hupper
  have hrep : (((sInf B).toReal : ℝ) : EReal) = sInf B :=
    EReal.coe_toReal hnottop hnotbot
  have hrealLower : (sInf B).toReal ≤ sInf A := by
    apply le_csInf ⟨a, ha⟩
    intro x hx
    have hh : sInf B ≤ (x : EReal) := sInf_le ⟨x, hx, rfl⟩
    rw [← hrep] at hh
    exact EReal.coe_le_coe_iff.mp hh
  have hrealUpper : sInf A ≤ (sInf B).toReal := by
    have hh : ((sInf A : ℝ) : EReal) ≤ sInf B := by
      apply le_sInf
      rintro z ⟨x, hx, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (csInf_le ⟨b, hb⟩ hx)
    rw [← hrep] at hh
    exact EReal.coe_le_coe_iff.mp hh
  change sInf B = ((sInf A : ℝ) : EReal)
  rw [← hrep]
  exact congrArg (fun r : ℝ => (r : EReal))
    (le_antisymm hrealLower hrealUpper)

def eRealFiniteDomain (u : E → EReal) : Set E := {x | u x ≠ ⊤}

noncomputable def eRealFiniteValue (u : E → EReal) (x : E) : ℝ :=
  (u x).toReal

theorem eRealFiniteValue_coe (u : E → EReal)
    (hNoBot : ∀ x, u x ≠ ⊥) (x : E)
    (hx : x ∈ eRealFiniteDomain u) :
    ((eRealFiniteValue u x : ℝ) : EReal) = u x := by
  exact EReal.coe_toReal hx (hNoBot x)

theorem finiteDomainExtend_eRealFiniteValue_eq
    (u : E → EReal) (hNoBot : ∀ x, u x ≠ ⊥) :
    finiteDomainExtend (eRealFiniteDomain u) (eRealFiniteValue u) = u := by
  funext x
  by_cases hx : x ∈ eRealFiniteDomain u
  · simpa [finiteDomainExtend, hx] using
      (eRealFiniteValue_coe u hNoBot x hx)
  · have htop : u x = ⊤ := by
      simpa only [eRealFiniteDomain, Set.mem_ofPred_eq, not_ne_iff] using hx
    simp [finiteDomainExtend, hx, htop]

theorem eRealFiniteValue_lsc
    [TopologicalSpace E] (u : E → EReal)
    (hNoBot : ∀ x, u x ≠ ⊥) (hu : LowerSemicontinuous u) :
    LowerSemicontinuous
      (finiteDomainExtend (eRealFiniteDomain u) (eRealFiniteValue u)) := by
  rw [finiteDomainExtend_eRealFiniteValue_eq u hNoBot]
  exact hu

theorem eReal_sInf_ignores_top (u : E → EReal) (Q : Set E) :
    sInf (u '' Q) = sInf (u '' (Q ∩ eRealFiniteDomain u)) := by
  apply le_antisymm
  · apply le_sInf
    rintro z ⟨x, hx, rfl⟩
    exact sInf_le ⟨x, hx.1, rfl⟩
  · apply le_sInf
    rintro z ⟨x, hx, rfl⟩
    by_cases hfin : x ∈ eRealFiniteDomain u
    · exact sInf_le ⟨x, ⟨hx, hfin⟩, rfl⟩
    · have htop : u x = ⊤ := by
        simpa only [eRealFiniteDomain, Set.mem_ofPred_eq, not_ne_iff] using hfin
      simp [htop]

theorem eRealFiniteObjective_coe
    (P f : E → EReal)
    (hPNoBot : ∀ x, P x ≠ ⊥) (hfNoBot : ∀ x, f x ≠ ⊥)
    (x : E) (hx : x ∈ eRealFiniteDomain P ∩ eRealFiniteDomain f) :
    (((eRealFiniteValue P x + eRealFiniteValue f x : ℝ) : EReal)) =
      P x + f x := by
  rw [EReal.coe_add, eRealFiniteValue_coe P hPNoBot x hx.1,
    eRealFiniteValue_coe f hfNoBot x hx.2]

theorem eRealFiniteObjective_domain
    (P f : E → EReal)
    (hPNoBot : ∀ x, P x ≠ ⊥) (hfNoBot : ∀ x, f x ≠ ⊥) :
    eRealFiniteDomain (fun x => P x + f x) =
      eRealFiniteDomain P ∩ eRealFiniteDomain f := by
  ext x
  simp only [eRealFiniteDomain, Set.mem_ofPred_eq, Set.mem_inter_iff]
  exact EReal.add_ne_top_iff_ne_top₂ (hPNoBot x) (hfNoBot x)

theorem eRealFiniteObjective_image
    (P f : E → EReal)
    (hPNoBot : ∀ x, P x ≠ ⊥) (hfNoBot : ∀ x, f x ≠ ⊥)
    (Q : Set E) :
    (fun x => P x + f x) ''
        (Q ∩ eRealFiniteDomain (fun x => P x + f x)) =
      (fun a : ℝ => (a : EReal)) ''
        ((fun x => eRealFiniteValue P x + eRealFiniteValue f x) ''
          (Q ∩ (eRealFiniteDomain P ∩ eRealFiniteDomain f))) := by
  rw [eRealFiniteObjective_domain P f hPNoBot hfNoBot]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨eRealFiniteValue P x + eRealFiniteValue f x,
      ⟨x, hx, rfl⟩,
      eRealFiniteObjective_coe P f hPNoBot hfNoBot x hx.2⟩
  · rintro ⟨a, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (eRealFiniteObjective_coe P f hPNoBot hfNoBot x hx.2).symm⟩

theorem eReal_source_inf_Q_eq_finite
    (P f : E → EReal)
    (hPNoBot : ∀ x, P x ≠ ⊥) (hfNoBot : ∀ x, f x ≠ ⊥)
    (Q : Set E)
    (hNonempty : (Q ∩ (eRealFiniteDomain P ∩ eRealFiniteDomain f)).Nonempty)
    (hBound : ∃ b : ℝ,
      ∀ x ∈ Q ∩ (eRealFiniteDomain P ∩ eRealFiniteDomain f),
        (b : EReal) ≤ P x + f x) :
    sInf ((fun x => P x + f x) '' Q) =
      ((sInf ((fun x => eRealFiniteValue P x + eRealFiniteValue f x) ''
        (Q ∩ (eRealFiniteDomain P ∩ eRealFiniteDomain f))) : ℝ) : EReal) := by
  let A : Set ℝ :=
    (fun x => eRealFiniteValue P x + eRealFiniteValue f x) ''
      (Q ∩ (eRealFiniteDomain P ∩ eRealFiniteDomain f))
  have hA : A.Nonempty := by
    obtain ⟨x, hx⟩ := hNonempty
    exact ⟨_, x, hx, rfl⟩
  have hAb : BddBelow A := by
    obtain ⟨b, hb⟩ := hBound
    refine ⟨b, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    have heq := eRealFiniteObjective_coe P f hPNoBot hfNoBot x hx.2
    have h := hb x hx
    rw [← heq] at h
    exact EReal.coe_le_coe_iff.mp h
  calc
    sInf ((fun x => P x + f x) '' Q) =
        sInf ((fun x => P x + f x) ''
          (Q ∩ eRealFiniteDomain (fun x => P x + f x))) :=
      eReal_sInf_ignores_top (fun x => P x + f x) Q
    _ = sInf ((fun a : ℝ => (a : EReal)) '' A) := by
      rw [eRealFiniteObjective_image P f hPNoBot hfNoBot Q]
    _ = ((sInf A : ℝ) : EReal) := eReal_sInf_coe_of_bddBelow A hA hAb

theorem eReal_source_lower_bound_of_inf_gt_bot
    (F : E → EReal) (Q : Set E)
    (hA4 : (⊥ : EReal) < sInf (F '' Q)) :
    ∃ b : ℝ, ∀ x ∈ Q, (b : EReal) ≤ F x := by
  obtain ⟨b, _, hb⟩ := EReal.exists_rat_btwn_of_lt hA4
  refine ⟨(b : ℝ), ?_⟩
  intro x hx
  exact hb.le.trans (sInf_le ⟨x, hx, rfl⟩)

theorem eReal_source_inf_Q_eq_finite_of_A4
    (P f : E → EReal)
    (hPNoBot : ∀ x, P x ≠ ⊥) (hfNoBot : ∀ x, f x ≠ ⊥)
    (Q : Set E)
    (hNonempty : (Q ∩ (eRealFiniteDomain P ∩ eRealFiniteDomain f)).Nonempty)
    (hA4 : (⊥ : EReal) < sInf ((fun x => P x + f x) '' Q)) :
    sInf ((fun x => P x + f x) '' Q) =
      ((sInf ((fun x => eRealFiniteValue P x + eRealFiniteValue f x) ''
        (Q ∩ (eRealFiniteDomain P ∩ eRealFiniteDomain f))) : ℝ) : EReal) := by
  apply eReal_source_inf_Q_eq_finite P f hPNoBot hfNoBot Q hNonempty
  obtain ⟨b, hb⟩ := eReal_source_lower_bound_of_inf_gt_bot
    (fun x => P x + f x) Q hA4
  exact ⟨b, fun x hx => hb x hx.1⟩

/-- Convexity of the original extended-real function through its epigraph. -/
def ERealEpigraphConvex [AddCommMonoid E] [Module ℝ E]
    (u : E → EReal) : Prop :=
  Convex ℝ {zr : E × ℝ | u zr.1 ≤ (zr.2 : EReal)}

theorem eRealEpigraphConvex_finite_rep
    [AddCommMonoid E] [Module ℝ E]
    (u : E → EReal) (hNoBot : ∀ x, u x ≠ ⊥)
    (hconv : ERealEpigraphConvex u) :
    ConvexOn ℝ (eRealFiniteDomain u) (eRealFiniteValue u) := by
  let D := eRealFiniteDomain u
  let v := eRealFiniteValue u
  have hcombo (x y : E) (hx : x ∈ D) (hy : y ∈ D)
      (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      a • x + b • y ∈ D ∧
        v (a • x + b • y) ≤ a * v x + b * v y := by
    have hxe : (x, v x) ∈ {zr : E × ℝ | u zr.1 ≤ (zr.2 : EReal)} := by
      change u x ≤ (v x : EReal)
      rw [eRealFiniteValue_coe u hNoBot x hx]
    have hye : (y, v y) ∈ {zr : E × ℝ | u zr.1 ≤ (zr.2 : EReal)} := by
      change u y ≤ (v y : EReal)
      rw [eRealFiniteValue_coe u hNoBot y hy]
    have h := hconv hxe hye ha hb hab
    have hle : u (a • x + b • y) ≤
        ((a * v x + b * v y : ℝ) : EReal) := by
      simpa [ERealEpigraphConvex, Prod.smul_mk, Prod.mk_add_mk,
        smul_eq_mul] using h
    have hz : a • x + b • y ∈ D := by
      change u (a • x + b • y) ≠ ⊤
      intro ht
      rw [ht] at hle
      exact (not_le_of_gt (EReal.coe_lt_top _)) hle
    refine ⟨hz, ?_⟩
    have hfinite := eRealFiniteValue_coe u hNoBot _ hz
    exact EReal.coe_le_coe_iff.mp (hfinite.symm ▸ hle)
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    exact (hcombo x y hx hy a b ha hb hab).1
  · intro x hx y hy a b ha hb hab
    exact (hcombo x y hx hy a b ha hb hab).2

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The paper's source objective infimum identity (2.2), with `Q` exactly
`closure (dom φ)`, for proper extended-real convex summands. The real-valued
representatives are used only where both summands are finite. -/
theorem eReal_source_inf_S_eq_inf_Q
    (P f φ : E → EReal)
    (hPNoBot : ∀ x, P x ≠ ⊥)
    (hfNoBot : ∀ x, f x ≠ ⊥)
    (hφNoBot : ∀ x, φ x ≠ ⊥)
    (hPConvex : ERealEpigraphConvex P)
    (hfConvex : ERealEpigraphConvex f)
    (hφConvex : ERealEpigraphConvex φ)
    (hφf : eRealFiniteDomain φ ⊆ eRealFiniteDomain f)
    (hv : ∃ v ∈ eRealFiniteDomain P,
      v ∈ interior (eRealFiniteDomain φ))
    (hBound : ∃ b : ℝ,
      ∀ x ∈ (eRealFiniteDomain P ∩ eRealFiniteDomain f) ∩
        closure (eRealFiniteDomain φ),
        (b : EReal) ≤ P x + f x) :
    sInf ((fun x => eRealFiniteValue P x + eRealFiniteValue f x) ''
      (eRealFiniteDomain P ∩ eRealFiniteDomain φ)) =
    sInf ((fun x => eRealFiniteValue P x + eRealFiniteValue f x) ''
      ((eRealFiniteDomain P ∩ eRealFiniteDomain f) ∩
        closure (eRealFiniteDomain φ))) := by
  let domP := eRealFiniteDomain P
  let domf := eRealFiniteDomain f
  let domφ := eRealFiniteDomain φ
  let Preal := eRealFiniteValue P
  let freal := eRealFiniteValue f
  have hPc := eRealEpigraphConvex_finite_rep P hPNoBot hPConvex
  have hfc := eRealEpigraphConvex_finite_rep f hfNoBot hfConvex
  have hφc := eRealEpigraphConvex_finite_rep φ hφNoBot hφConvex
  have hF : ConvexOn ℝ (domP ∩ domf) (fun x => Preal x + freal x) := by
    refine ⟨hPc.1.inter hfc.1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hp := hPc.2 hx.1 hy.1 ha hb hab
    have hf := hfc.2 hx.2 hy.2 ha hb hab
    simp only [smul_eq_mul] at *
    linarith
  have hbelow : BddBelow
      ((fun x => Preal x + freal x) ''
        ((domP ∩ domf) ∩ closure domφ)) := by
    obtain ⟨b, hb⟩ := hBound
    refine ⟨b, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    have hreal := eRealFiniteObjective_coe P f hPNoBot hfNoBot x hx.1
    have h := hb x hx
    rw [← hreal] at h
    exact EReal.coe_le_coe_iff.mp h
  obtain ⟨v, hvP, hvI⟩ := hv
  exact source_inf_feasible_eq_inf_closure
    domP domφ domf (fun x => Preal x + freal x)
    hPc.1 hφc.1 hφf hF v hvP hvI hbelow

end FullRelative
