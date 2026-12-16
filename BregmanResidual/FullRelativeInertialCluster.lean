import BregmanResidual.FullRelativeClosedObjective
import BregmanResidual.FullRelativeAlgorithm2Invariant
namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E]

/-- Every convergent subsequence of feasible points with convergent objective
value has an optimal limit, for source-style closed extended-real summands. -/
theorem source_optimal_cluster_of_closed_summands
    (domP domf domφ : Set E) (P f : E → ℝ)
    (hPclosed : LowerSemicontinuous (finiteDomainExtend domP P))
    (hfclosed : LowerSemicontinuous (finiteDomainExtend domf f))
    (hφf : domφ ⊆ domf)
    (hbelow : BddBelow
      ((fun q => P q + f q) '' ((domP ∩ domf) ∩ closure domφ)))
    (x : ℕ → E) (hx : ∀ k, x k ∈ domP ∩ domφ)
    (hobj : Filter.Tendsto (fun k => P (x k) + f (x k))
      Filter.atTop
      (nhds (sInf ((fun q => P q + f q) ''
        ((domP ∩ domf) ∩ closure domφ)))))
    (κ : ℕ → ℕ) (hκ : StrictMono κ) (u : E)
    (hu : Filter.Tendsto (fun j => x (κ j)) Filter.atTop (nhds u)) :
    u ∈ (domP ∩ domf) ∩ closure domφ ∧
      P u + f u = sInf ((fun q => P q + f q) ''
        ((domP ∩ domf) ∩ closure domφ)) := by
  let Fstar : ℝ := sInf ((fun q => P q + f q) ''
    ((domP ∩ domf) ∩ closure domφ))
  have hobjκ : Filter.Tendsto (fun j => P (x (κ j)) + f (x (κ j)))
      Filter.atTop (nhds Fstar) := by
    exact hobj.comp hκ.tendsto_atTop
  have hsublevel : ∀ η : ℝ, 0 < η →
      u ∈ {v : E | v ∈ domP ∩ domf ∧ P v + f v ≤ Fstar + η} := by
    intro η hη
    have hclosed := closed_finite_sum_sublevel_of_closed_summands
      domP domf P f hPclosed hfclosed (Fstar + η)
    have hev : ∀ᶠ j : ℕ in Filter.atTop,
        P (x (κ j)) + f (x (κ j)) < Fstar + η :=
      hobjκ.eventually (eventually_lt_nhds (by linarith))
    have hmem : ∀ᶠ j : ℕ in Filter.atTop,
        x (κ j) ∈ {v : E | v ∈ domP ∩ domf ∧
          P v + f v ≤ Fstar + η} := by
      apply hev.mono
      intro j hj
      exact ⟨⟨(hx (κ j)).1, hφf (hx (κ j)).2⟩, hj.le⟩
    exact hclosed.mem_of_tendsto hu hmem
  have hdomain : u ∈ domP ∩ domf := (hsublevel 1 (by norm_num)).1
  have hclosure : u ∈ closure domφ := by
    apply isClosed_closure.mem_of_tendsto hu
    exact Filter.Eventually.of_forall (fun j =>
      subset_closure (hx (κ j)).2)
  have hFu : P u + f u ≤ Fstar := by
    by_contra h
    have hη : 0 < ((P u + f u) - Fstar) / 2 := by linarith
    have hh := (hsublevel _ hη).2
    linarith
  have hFstar : Fstar ≤ P u + f u :=
    csInf_le hbelow ⟨u, ⟨hdomain, hclosure⟩, rfl⟩
  exact ⟨⟨hdomain, hclosure⟩, le_antisymm hFu hFstar⟩

/-- The shifted objective sequence supplied by Algorithm 2 determines the
objective limit along all original iterates, including arbitrary clusters. -/
theorem algorithm2_optimal_cluster_of_objective_tendsto
    (domP domf domφ : Set E) (P f : E → ℝ)
    (hPclosed : LowerSemicontinuous (finiteDomainExtend domP P))
    (hfclosed : LowerSemicontinuous (finiteDomainExtend domf f))
    (hφf : domφ ⊆ domf)
    (hbelow : BddBelow
      ((fun q => P q + f q) '' ((domP ∩ domf) ∩ closure domφ)))
    (x : ℕ → E) (hx : ∀ k, x k ∈ domP ∩ domφ)
    (hobjshift : Filter.Tendsto (fun k => P (x (k + 1)) + f (x (k + 1)))
      Filter.atTop
      (nhds (sInf ((fun q => P q + f q) ''
        ((domP ∩ domf) ∩ closure domφ)))))
    (κ : ℕ → ℕ) (hκ : StrictMono κ) (u : E)
    (hu : Filter.Tendsto (fun j => x (κ j)) Filter.atTop (nhds u)) :
    u ∈ (domP ∩ domf) ∩ closure domφ ∧
      P u + f u = sInf ((fun q => P q + f q) ''
        ((domP ∩ domf) ∩ closure domφ)) := by
  have hobj : Filter.Tendsto (fun k => P (x k) + f (x k))
      Filter.atTop
      (nhds (sInf ((fun q => P q + f q) ''
        ((domP ∩ domf) ∩ closure domφ)))) := by
    apply (Filter.tendsto_add_atTop_iff_nat
      (f := fun k => P (x k) + f (x k)) 1).mp
    simpa using hobjshift
  exact source_optimal_cluster_of_closed_summands
    domP domf domφ P f hPclosed hfclosed hφf hbelow
    x hx hobj κ hκ u hu

variable [InnerProductSpace ℝ E]

/-- Source Algorithm 2's bounded-sequence conclusion, stated for every
convergent subsequence; boundedness in finite dimension supplies such
subsequences independently. -/
theorem algorithm2_source_every_cluster_optimal
    (domP domφ domf X : Set E)
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (x z t g Δ : ℕ → E) (δ θ : ℕ → ℝ)
    (γ α lam L τ σ : ℝ)
    (hP : ConvexOn ℝ domP P)
    (hφ : ConvexOn ℝ domφ φ)
    (hf : ConvexOn ℝ domf f) (hφf : domφ ⊆ domf)
    (hfgrad : ∀ y ∈ interior domφ,
      HasFDerivAt f (innerSL ℝ (gradf y)) y)
    (hφgrad : ∀ y ∈ interior domφ,
      HasFDerivAt φ (innerSL ℝ (gradφ y)) y)
    (hC : RestrictedInertialSmoothnessOn X domP domφ f φ
      gradf gradφ L τ γ)
    (hv : ∃ v ∈ domP, v ∈ interior domφ)
    (hbelow : BddBelow
      ((fun q => P q + f q) '' ((domP ∩ domf) ∩ closure domφ)))
    (hPclosed : LowerSemicontinuous (finiteDomainExtend domP P))
    (hfclosed : LowerSemicontinuous (finiteDomainExtend domf f))
    (hx0 : x 0 ∈ domP ∩ domφ)
    (ht : ∀ k, t (k + 1) ∈ domP ∩ domφ)
    (hz : ∀ k, z k ∈ interior domφ ∩ X)
    (hθ0 : θ 0 = 1) (hθ : ∀ k, 0 < θ k)
    (hθ1 : ∀ k, θ k ≤ 1) (hγ : 1 ≤ γ)
    (hα : γ + 1 ≤ α)
    (hupper : ∀ k, 1 ≤ k →
      θ k ≤ (α - 1) / ((k : ℝ) + α - 1))
    (hdefect : ∀ k, 0 ≤ momentumDefect θ γ k)
    (hlam : 0 < lam) (hcoeff : 0 ≤ lam - τ * L - lam * σ)
    (hupdate : ∀ k, x (k + 1) =
      (1 - θ k) • x k + θ k • t (k + 1))
    (hcert : ∀ k, IsDeltaSubgradientOn domP P (g k) (δ k) (t (k + 1)))
    (hinclude : ∀ k, Δ k = g k +
      gradf ((1 - θ k) • x k + θ k • z k) +
      (lam * (θ k) ^ (γ - 1)) •
        (gradφ (z (k + 1)) - gradφ (z k)))
    (hstop : ∀ k,
      bregman φ gradφ (t (k + 1)) (z (k + 1)) +
        (θ k) ^ (1 - γ) *
          (δ k + (‖t (k + 1)‖ + ((k : ℝ) + 1)) * ‖Δ k‖) / lam ≤
      σ * bregman φ gradφ (t (k + 1)) (z k))
    (κ : ℕ → ℕ) (hκ : StrictMono κ) (u : E)
    (hu : Filter.Tendsto (fun j => x (κ j)) Filter.atTop (nhds u)) :
    u ∈ (domP ∩ domf) ∩ closure domφ ∧
      P u + f u = sInf ((fun q => P q + f q) ''
        ((domP ∩ domf) ∩ closure domφ)) := by
  have hx := algorithm2_source_x_feasible domP domφ x t θ
    hP.1 hφ.1 hx0 ht (fun k => (hθ k).le) hθ1 hupdate
  have hobj := algorithm2_source_objective_tendsto_from_initial
    domP domφ domf X P f φ gradf gradφ x z t g Δ δ θ
    γ α lam L τ σ hP hφ hf hφf hfgrad hφgrad hC hv hbelow
    hx0 ht hz hθ0 hθ hθ1 hγ hα hupper hdefect hlam hcoeff
    hupdate hcert hinclude hstop
  exact algorithm2_optimal_cluster_of_objective_tendsto
    domP domf domφ P f hPclosed hfclosed hφf hbelow
    x hx hobj κ hκ u hu

theorem algorithm2_exists_optimal_cluster_of_bounded
    [FiniteDimensional ℝ E]
    (domP domf domφ : Set E) (P f : E → ℝ)
    (hPclosed : LowerSemicontinuous (finiteDomainExtend domP P))
    (hfclosed : LowerSemicontinuous (finiteDomainExtend domf f))
    (hφf : domφ ⊆ domf)
    (hbelow : BddBelow
      ((fun q => P q + f q) '' ((domP ∩ domf) ∩ closure domφ)))
    (x : ℕ → E) (hx : ∀ k, x k ∈ domP ∩ domφ)
    (hxBound : Bornology.IsBounded (Set.range x))
    (hobjshift : Filter.Tendsto (fun k => P (x (k + 1)) + f (x (k + 1)))
      Filter.atTop
      (nhds (sInf ((fun q => P q + f q) ''
        ((domP ∩ domf) ∩ closure domφ))))) :
    ∃ u : E, u ∈ (domP ∩ domf) ∩ closure domφ ∧
      P u + f u = sInf ((fun q => P q + f q) ''
        ((domP ∩ domf) ∩ closure domφ)) ∧
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        Filter.Tendsto (fun j => x (κ j)) Filter.atTop (nhds u) := by
  have hcompact : IsCompact (closure (Set.range x)) :=
    hxBound.isCompact_closure
  have hevent : ∀ᶠ k : ℕ in Filter.atTop,
      x k ∈ closure (Set.range x) :=
    Filter.Eventually.of_forall
      (fun k => subset_closure (show x k ∈ Set.range x from ⟨k, rfl⟩))
  obtain ⟨u, _, huCluster⟩ :=
    hcompact.exists_mapClusterPt_of_frequently hevent.frequently
  obtain ⟨κ, hκmono, hxSub⟩ := huCluster.tendsto_subseq
  have hu := algorithm2_optimal_cluster_of_objective_tendsto
    domP domf domφ P f hPclosed hfclosed hφf hbelow
    x hx hobjshift κ hκmono u
    (by simpa only [Function.comp_def] using hxSub)
  exact ⟨u, hu.1, hu.2, κ, hκmono,
    by simpa only [Function.comp_def] using hxSub⟩

end FullRelative
