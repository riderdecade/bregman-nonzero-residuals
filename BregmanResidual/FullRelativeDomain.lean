import Mathlib

/-!
The source Assumption A domain bridge. The objective is represented by a
real-valued representative only on its finite domain `domP ∩ domf`; its
values outside that domain are never used. The Bregman kernel domain is
kept separately, and `S = domP ∩ domφ`, `Q = closure domφ`.
-/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem source_segment_mem_feasible
    (domP domφ : Set E)
    (hP : Convex ℝ domP) (hφ : Convex ℝ domφ)
    (v w : E) (hvP : v ∈ domP) (hvI : v ∈ interior domφ)
    (hwP : w ∈ domP) (hwQ : w ∈ closure domφ)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - t) • w + t • v ∈ domP ∩ domφ := by
  have hpt : 0 < 1 - t := by linarith [ht.2]
  have hsum : (1 - t) + t = 1 := by ring
  have hPmem : (1 - t) • w + t • v ∈ domP :=
    hP hwP hvP hpt.le ht.1.le hsum
  have hopen : t • v + (1 - t) • w ∈ openSegment ℝ v w := by
    exact ⟨t, 1 - t, ht.1, hpt, by ring, rfl⟩
  have hI : t • v + (1 - t) • w ∈ interior domφ :=
    (hφ.openSegment_interior_closure_subset_interior hvI hwQ) hopen
  exact ⟨hPmem, interior_subset (by simpa [add_comm] using hI)⟩

theorem source_segment_objective_bound
    (domP domφ domf : Set E) (F : E → ℝ)
    (hP : Convex ℝ domP) (hφ : Convex ℝ domφ)
    (hφf : domφ ⊆ domf)
    (hF : ConvexOn ℝ (domP ∩ domf) F)
    (v w : E) (hvP : v ∈ domP) (hvI : v ∈ interior domφ)
    (hwP : w ∈ domP) (hwf : w ∈ domf)
    (hwQ : w ∈ closure domφ)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    F ((1 - t) • w + t • v) ≤ (1 - t) * F w + t * F v := by
  have hvφ : v ∈ domφ := interior_subset hvI
  have hwD : w ∈ domP ∩ domf := ⟨hwP, hwf⟩
  have hvD : v ∈ domP ∩ domf := ⟨hvP, hφf hvφ⟩
  have hpt : 0 ≤ 1 - t := by linarith [ht.2]
  have hsum : (1 - t) + t = 1 := by ring
  exact hF.2 hwD hvD hpt ht.1.le hsum

theorem source_inf_feasible_le_finite_closure_point
    (domP domφ domf : Set E) (F : E → ℝ)
    (hP : Convex ℝ domP) (hφ : Convex ℝ domφ)
    (hφf : domφ ⊆ domf)
    (hF : ConvexOn ℝ (domP ∩ domf) F)
    (v : E) (hvP : v ∈ domP) (hvI : v ∈ interior domφ)
    (hbelow : BddBelow (F '' (domP ∩ domφ)))
    (w : E) (hwP : w ∈ domP) (hwf : w ∈ domf)
    (hwQ : w ∈ closure domφ) :
    sInf (F '' (domP ∩ domφ)) ≤ F w := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht (n : ℕ) (hn : 1 ≤ n) : t n ∈ Set.Ioo (0 : ℝ) 1 := by
    have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hden : 0 < (n : ℝ) + 1 := by linarith
    constructor
    · exact div_pos one_pos hden
    · apply (div_lt_iff₀ hden).2
      linarith
  have hnear (n : ℕ) (hn : 1 ≤ n) :
      sInf (F '' (domP ∩ domφ)) ≤
        (1 - t n) * F w + t n * F v := by
    let z : E := (1 - t n) • w + t n • v
    have hz : z ∈ domP ∩ domφ :=
      source_segment_mem_feasible domP domφ hP hφ v w hvP hvI
        hwP hwQ (t n) (ht n hn)
    have hvalue : sInf (F '' (domP ∩ domφ)) ≤ F z :=
      csInf_le hbelow ⟨z, hz, rfl⟩
    exact hvalue.trans (source_segment_objective_bound
      domP domφ domf F hP hφ hφf hF v w hvP hvI
      hwP hwf hwQ (t n) (ht n hn))
  have htend : Filter.Tendsto t Filter.atTop (nhds (0 : ℝ)) := by
    simpa [t] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcont : Continuous (fun u : ℝ => (1 - u) * F w + u * F v) := by
    fun_prop
  have hlim : Filter.Tendsto
      (fun n => (1 - t n) * F w + t n * F v)
      Filter.atTop (nhds (F w)) := by
    simpa [Function.comp_def] using (hcont.tendsto 0).comp htend
  have hneg : Filter.Tendsto
      (fun n => -((1 - t n) * F w + t n * F v))
      Filter.atTop (nhds (-F w)) := hlim.neg
  have hbound : ∀ᶠ n in Filter.atTop,
      -((1 - t n) * F w + t n * F v) ≤
        -sInf (F '' (domP ∩ domφ)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    linarith [hnear n hn]
  have hlimit := le_of_tendsto hneg hbound
  linarith

theorem source_inf_feasible_eq_inf_closure
    (domP domφ domf : Set E) (F : E → ℝ)
    (hP : Convex ℝ domP) (hφ : Convex ℝ domφ)
    (hφf : domφ ⊆ domf)
    (hF : ConvexOn ℝ (domP ∩ domf) F)
    (v : E) (hvP : v ∈ domP) (hvI : v ∈ interior domφ)
    (hbelow : BddBelow (F '' ((domP ∩ domf) ∩ closure domφ))) :
    sInf (F '' (domP ∩ domφ)) =
      sInf (F '' ((domP ∩ domf) ∩ closure domφ)) := by
  let S : Set E := domP ∩ domφ
  let T : Set E := (domP ∩ domf) ∩ closure domφ
  have hsub : S ⊆ T := by
    intro x hx
    exact ⟨⟨hx.1, hφf hx.2⟩, subset_closure hx.2⟩
  have hvφ : v ∈ domφ := interior_subset hvI
  have hvS : v ∈ S := ⟨hvP, hvφ⟩
  have hSnonempty : (F '' S).Nonempty := ⟨F v, ⟨v, hvS, rfl⟩⟩
  have hTnonempty : (F '' T).Nonempty := ⟨F v, ⟨v, hsub hvS, rfl⟩⟩
  have hSbelow : BddBelow (F '' S) := by
    obtain ⟨b, hb⟩ := hbelow
    refine ⟨b, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    exact hb ⟨x, hsub hx, rfl⟩
  change sInf (F '' S) = sInf (F '' T)
  apply le_antisymm
  · apply le_csInf hTnonempty
    rintro z ⟨w, hw, rfl⟩
    exact source_inf_feasible_le_finite_closure_point
      domP domφ domf F hP hφ hφf hF v hvP hvI hSbelow
      w hw.1.1 hw.1.2 hw.2
  · apply le_csInf hSnonempty
    rintro z ⟨w, hw, rfl⟩
    exact csInf_le hbelow ⟨w, hsub hw, rfl⟩

theorem source_near_optimal_feasible
    (domP domφ domf : Set E) (F : E → ℝ)
    (hP : Convex ℝ domP) (hφ : Convex ℝ domφ)
    (hφf : domφ ⊆ domf)
    (hF : ConvexOn ℝ (domP ∩ domf) F)
    (v : E) (hvP : v ∈ domP) (hvI : v ∈ interior domφ)
    (hbelow : BddBelow (F '' ((domP ∩ domf) ∩ closure domφ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ w ∈ domP ∩ domφ,
      F w - sInf (F '' ((domP ∩ domf) ∩ closure domφ)) < ε := by
  have hvφ : v ∈ domφ := interior_subset hvI
  have hSnonempty : (F '' (domP ∩ domφ)).Nonempty :=
    ⟨F v, ⟨v, ⟨hvP, hvφ⟩, rfl⟩⟩
  have heq := source_inf_feasible_eq_inf_closure
    domP domφ domf F hP hφ hφf hF v hvP hvI hbelow
  obtain ⟨z, ⟨w, hw, rfl⟩, hz⟩ :=
    exists_lt_of_csInf_lt hSnonempty
      (lt_add_of_pos_right _ hε)
  refine ⟨w, hw, ?_⟩
  rw [heq] at hz
  linarith

theorem source_growing_radius_eventually_contains
    (t : ℕ → E) (w : E) :
    ∃ m : ℕ, ∀ k, m ≤ k →
      ‖w‖ ≤ max ((k : ℝ) + 1) ‖t k‖ := by
  obtain ⟨m, hm⟩ := exists_nat_gt ‖w‖
  refine ⟨m, ?_⟩
  intro k hmk
  have hmkR : (m : ℝ) ≤ k := by exact_mod_cast hmk
  have hle : ‖w‖ ≤ (k : ℝ) + 1 := by linarith
  exact hle.trans (le_max_left _ _)

end FullRelative
