import BregmanResidual.FullRelativeTailSummable
/-! The source Assumption B3/B4 sequence conditions, with domain membership
and boundedness kept explicit. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def SourceB3 (domφ : Set E) (φ : E → ℝ) (gradφ : E → E) : Prop :=
  ∀ (u : ℕ → E) (z : E),
    (∀ k, u k ∈ interior domφ) → z ∈ domφ →
    Filter.Tendsto u Filter.atTop (nhds z) →
    Filter.Tendsto (fun k => bregman φ gradφ z (u k))
      Filter.atTop (nhds (0 : ℝ))

def SourceB4 (domφ : Set E) (φ : E → ℝ) (gradφ : E → E) : Prop :=
  ∀ (u v : ℕ → E) (z : E),
    (∀ k, u k ∈ domφ) →
    (∀ k, v k ∈ interior domφ) →
    Bornology.IsBounded (Set.range u) →
    Filter.Tendsto v Filter.atTop (nhds z) →
    Filter.Tendsto (fun k => bregman φ gradφ (u k) (v k))
      Filter.atTop (nhds (0 : ℝ)) →
    Filter.Tendsto u Filter.atTop (nhds z)

theorem sourceB4_reported_subsequence_transfer
    (domφ : Set E) (φ : E → ℝ) (gradφ : E → E)
    (hB4 : SourceB4 domφ φ gradφ)
    (x t : ℕ → E)
    (hxI : ∀ k, x k ∈ interior domφ)
    (htφ : ∀ k, t (k + 1) ∈ domφ)
    (htBound : Bornology.IsBounded (Set.range (fun k => t (k + 1))))
    (hD : Filter.Tendsto
      (fun k => bregman φ gradφ (t (k + 1)) (x k))
      Filter.atTop (nhds (0 : ℝ)))
    (κ : ℕ → ℕ) (hκ : Filter.Tendsto κ Filter.atTop Filter.atTop)
    (z : E) (hxSub : Filter.Tendsto (fun j => x (κ j))
      Filter.atTop (nhds z)) :
    Filter.Tendsto (fun j => t (κ j + 1))
      Filter.atTop (nhds z) := by
  apply hB4 (fun j => t (κ j + 1)) (fun j => x (κ j)) z
  · intro j
    exact htφ (κ j)
  · intro j
    exact hxI (κ j)
  · apply htBound.subset
    rintro y ⟨j, rfl⟩
    exact ⟨κ j, rfl⟩
  · exact hxSub
  · simpa only [Function.comp_def] using hD.comp hκ

theorem eventual_antitone_zero_of_subsequence
    (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (m : ℕ) (hmono : ∀ k, m ≤ k → a (k + 1) ≤ a k)
    (κ : ℕ → ℕ) (hκ : Filter.Tendsto κ Filter.atTop Filter.atTop)
    (hsub : Filter.Tendsto (fun j => a (κ j))
      Filter.atTop (nhds (0 : ℝ))) :
    Filter.Tendsto a Filter.atTop (nhds (0 : ℝ)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨J₁, hJ₁⟩ := (Metric.tendsto_atTop.mp hsub) ε hε
  obtain ⟨J₂, hJ₂⟩ :=
    Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hκ) m)
  let j := max J₁ J₂
  have hsmall : dist (a (κ j)) 0 < ε :=
    hJ₁ j (le_max_left _ _)
  have hκm : m ≤ κ j := hJ₂ j (le_max_right _ _)
  refine ⟨κ j, ?_⟩
  intro k hk
  have hle : a k ≤ a (κ j) := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (hmono k (hκm.trans hk)).trans ih
  have hsmall' : a (κ j) < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (ha (κ j))] using hsmall
  have hval : a k < ε := lt_of_le_of_lt hle hsmall'
  simpa [Real.dist_eq, abs_of_nonneg (ha k)] using hval

theorem sourceB3_bregman_full_zero_of_cluster
    (domφ : Set E) (φ : E → ℝ) (gradφ : E → E)
    (hB3 : SourceB3 domφ φ gradφ)
    (x : ℕ → E) (hxI : ∀ k, x k ∈ interior domφ)
    (z : E) (hzφ : z ∈ domφ)
    (hnonneg : ∀ k, 0 ≤ bregman φ gradφ z (x k))
    (hmono : ∃ m : ℕ, ∀ k, m ≤ k →
      bregman φ gradφ z (x (k + 1)) ≤
        bregman φ gradφ z (x k))
    (κ : ℕ → ℕ) (hκ : Filter.Tendsto κ Filter.atTop Filter.atTop)
    (hxSub : Filter.Tendsto (fun j => x (κ j))
      Filter.atTop (nhds z)) :
    Filter.Tendsto (fun k => bregman φ gradφ z (x k))
      Filter.atTop (nhds (0 : ℝ)) := by
  obtain ⟨m, hm⟩ := hmono
  apply eventual_antitone_zero_of_subsequence
    (fun k => bregman φ gradφ z (x k)) hnonneg m hm κ hκ
  exact hB3 (fun j => x (κ j)) z
    (fun j => hxI (κ j)) hzφ hxSub

theorem sourceB34_two_sequences_converge_of_cluster
    [FiniteDimensional ℝ E]
    (domφ : Set E) (φ : E → ℝ) (gradφ : E → E)
    (hB3 : SourceB3 domφ φ gradφ)
    (hB4 : SourceB4 domφ φ gradφ)
    (x t : ℕ → E)
    (hxI : ∀ k, x k ∈ interior domφ)
    (htφ : ∀ k, t (k + 1) ∈ domφ)
    (hxBound : Bornology.IsBounded (Set.range x))
    (htBound : Bornology.IsBounded (Set.range (fun k => t (k + 1))))
    (hstepD : Filter.Tendsto
      (fun k => bregman φ gradφ (t (k + 1)) (x k))
      Filter.atTop (nhds (0 : ℝ)))
    (z : E) (hzφ : z ∈ domφ)
    (hznn : ∀ k, 0 ≤ bregman φ gradφ z (x k))
    (hmono : ∃ m : ℕ, ∀ k, m ≤ k →
      bregman φ gradφ z (x (k + 1)) ≤
        bregman φ gradφ z (x k))
    (κ : ℕ → ℕ) (hκ : Filter.Tendsto κ Filter.atTop Filter.atTop)
    (hxSub : Filter.Tendsto (fun j => x (κ j))
      Filter.atTop (nhds z)) :
    Filter.Tendsto x Filter.atTop (nhds z) ∧
    Filter.Tendsto (fun k => t (k + 1)) Filter.atTop (nhds z) := by
  have hDzero := sourceB3_bregman_full_zero_of_cluster
    domφ φ gradφ hB3 x hxI z hzφ hznn hmono κ hκ hxSub
  have hcompact : IsCompact (closure (Set.range x)) :=
    hxBound.isCompact_closure
  have hxlim : Filter.Tendsto x Filter.atTop (nhds z) := by
    apply hcompact.tendsto_nhds_of_unique_mapClusterPt
    · exact Filter.Eventually.of_forall
        (fun k => subset_closure ⟨k, rfl⟩)
    · intro z' hz' hcluster
      obtain ⟨κ', hκ'mono, hxκ'⟩ := hcluster.tendsto_subseq
      have hκ'top : Filter.Tendsto κ' Filter.atTop Filter.atTop :=
        hκ'mono.tendsto_atTop
      have hconstBound : Bornology.IsBounded
          (Set.range (fun _ : ℕ => z)) := by
        simp
      have hconst : Filter.Tendsto (fun _ : ℕ => z)
          Filter.atTop (nhds z') := by
        apply hB4 (fun _ => z) (fun j => x (κ' j)) z'
        · intro j; exact hzφ
        · intro j; exact hxI (κ' j)
        · exact hconstBound
        · simpa only [Function.comp_def] using hxκ'
        · simpa only [Function.comp_def] using hDzero.comp hκ'top
      exact (tendsto_nhds_unique tendsto_const_nhds hconst).symm
  have htlim := hB4 (fun k => t (k + 1)) x z
    htφ hxI htBound hxlim hstepD
  exact ⟨hxlim, htlim⟩

theorem source_cluster_optimal_of_B4_closed_sublevels
    (domP domφ domf : Set E) (P f φ : E → ℝ) (gradφ : E → E)
    (hB1 : IsClosed domφ)
    (hφf : domφ ⊆ domf)
    (hB4 : SourceB4 domφ φ gradφ)
    (hclosedF : ∀ a : ℝ,
      IsClosed {z : E | z ∈ domP ∩ domf ∧ P z + f z ≤ a})
    (hbelow : BddBelow
      ((fun z => P z + f z) '' ((domP ∩ domf) ∩ closure domφ)))
    (x t : ℕ → E)
    (hxI : ∀ k, x k ∈ interior domφ)
    (htS : ∀ k, t (k + 1) ∈ domP ∩ domφ)
    (htBound : Bornology.IsBounded (Set.range (fun k => t (k + 1))))
    (hstepD : Filter.Tendsto
      (fun k => bregman φ gradφ (t (k + 1)) (x k))
      Filter.atTop (nhds (0 : ℝ)))
    (hFconv : Filter.Tendsto
      (fun k => P (t (k + 1)) + f (t (k + 1)))
      Filter.atTop
      (nhds (sInf ((fun z => P z + f z) ''
        ((domP ∩ domf) ∩ closure domφ)))))
    (κ : ℕ → ℕ) (hκ : Filter.Tendsto κ Filter.atTop Filter.atTop)
    (z : E) (hxSub : Filter.Tendsto (fun j => x (κ j))
      Filter.atTop (nhds z)) :
    z ∈ domP ∩ domφ ∧
      P z + f z = sInf ((fun z => P z + f z) ''
        ((domP ∩ domf) ∩ closure domφ)) := by
  let Fstar : ℝ := sInf ((fun z => P z + f z) ''
    ((domP ∩ domf) ∩ closure domφ))
  have htSub := sourceB4_reported_subsequence_transfer
    domφ φ gradφ hB4 x t hxI (fun k => (htS k).2)
    htBound hstepD κ hκ z hxSub
  have hzφ : z ∈ domφ :=
    hB1.mem_of_tendsto htSub
      (Filter.Eventually.of_forall (fun j => (htS (κ j)).2))
  have hFsub : Filter.Tendsto
      (fun j => P (t (κ j + 1)) + f (t (κ j + 1)))
      Filter.atTop (nhds Fstar) := by
    simpa only [Function.comp_def] using hFconv.comp hκ
  have hzSublevel (ε : ℝ) (hε : 0 < ε) :
      z ∈ {y : E | y ∈ domP ∩ domf ∧ P y + f y ≤ Fstar + ε} := by
    apply (hclosedF (Fstar + ε)).mem_of_tendsto htSub
    have hev := hFsub.eventually_le_const (show Fstar < Fstar + ε by linarith)
    filter_upwards [hev] with j hj
    exact ⟨⟨(htS (κ j)).1, hφf (htS (κ j)).2⟩, hj⟩
  have hzFinite : z ∈ domP ∩ domf := (hzSublevel 1 zero_lt_one).1
  have hzUpper : P z + f z ≤ Fstar :=
    le_of_forall_pos_le_add (fun ε hε => (hzSublevel ε hε).2)
  have hzLower : Fstar ≤ P z + f z :=
    csInf_le hbelow ⟨z, ⟨hzFinite, subset_closure hzφ⟩, rfl⟩
  exact ⟨⟨hzFinite.1, hzφ⟩, le_antisymm hzUpper hzLower⟩

end FullRelative
