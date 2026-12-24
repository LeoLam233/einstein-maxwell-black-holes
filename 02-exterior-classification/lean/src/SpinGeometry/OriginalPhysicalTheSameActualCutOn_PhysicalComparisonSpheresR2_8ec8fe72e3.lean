import C30RSeatSpin.OriginalPhysicalEveryLateOldPositivePageRetainsOnlyTheSameFixedLogarithmicFrontierLayersR2

/-! The comparison frontier contains precisely the measured end spheres of
the same original cut. Both directions use the retained positive-page chart:
the outgoing radial variation is still inside that actual open page, not an
artificial cap boundary. Compactness, connectedness and rim nonemptiness are
those of the already constructed same physical cut radius. -/
namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology
noncomputable section

variable {Q X I : Type*} [TopologicalSpace Q] [TopologicalSpace X] [T2Space X]
  [Fintype I] {Y : I→Type*} [∀ i,TopologicalSpace (Y i)]

theorem c30rTod2_the_same_original_cut_in_its_real_positive_page_is_connected_and_has_exactly_the_true_comparison_spheres_as_its_frontier
    (e : ∀ i,OpenPartialHomeomorph Q (ℝ×Y i)) (c : I→ℝ) {φ : I→ℝ→ℝ}
    (C : C30RTod5SamePhysicalCutRadius e c φ)
    (high : ∀ i,IsClosed {q : Q|q∈(e i).source ∧ c i≤(e i q).1})
    (sep : Pairwise (Disjoint on (fun i=>(e i).source)))
    (P : OpenPartialHomeomorph Q X)
    (keep : c30rTod5SameOriginalCut e c⊆P.source) :
    let K := P '' c30rTod5SameOriginalCut e c
    IsCompact K ∧ IsConnected K ∧ (frontier K).Nonempty ∧
      frontier K=⋃ i,(fun y : Y i=>P ((e i).symm (c i,y))) '' {y | (c i,y)∈(e i).target} := by
  intro K
  let A := c30rTod5SameOriginalCut e c
  obtain ⟨Kc,_,old⟩ :=
    c30rTod5_the_actual_retained_positive_page_has_no_comparison_frontier_except_its_own_original_fixed_logarithmic_layers
      e c high P C.compactCut keep
  have Kn : IsConnected K := C.connectedCut.image P (P.continuousOn.mono keep)
  have layer (i : I) (y : Y i) (yt : (c i,y)∈(e i).target) :
      P ((e i).symm (c i,y))∈frontier K := by
    let q := (e i).symm (c i,y)
    have qS : q∈(e i).source := (e i).map_target yt
    have rq : e i q=(c i,y) := (e i).right_inv yt
    have qA : q∈A := by
      intro deep
      obtain ⟨j,jS,jD⟩ := mem_iUnion.mp deep
      have eq : j=i := by
        by_contra h
        exact Set.disjoint_left.mp (sep h) jS qS
      subst j
      have no : ¬c i<(e i q).1 := by rw [rq]; exact lt_irrefl _
      exact no jD
    refine ⟨subset_closure (show P q∈K from ⟨q,qA,rfl⟩),?_⟩
    intro inner
    have qP : q∈P.source := keep qA
    let g (a : ℝ) : ℝ×Y i := (c i+a,y)
    have gc : Continuous g := (continuous_const.add continuous_id).prodMk continuous_const
    have g0 : g 0=(c i,y) := by simp [g]
    have f0 : ((e i).symm ∘ g) 0=q := congrArg (fun v : ℝ×Y i=>(e i).symm v) g0
    have fc : ContinuousAt ((e i).symm ∘ g) 0 :=
      ((e i).continuousOn_symm.continuousAt ((e i).open_target.mem_nhds (g0.symm ▸ yt))).comp gc.continuousAt
    have pc : ContinuousAt (P∘((e i).symm ∘ g)) 0 :=
      (P.continuousOn.continuousAt (P.open_source.mem_nhds (f0.symm ▸ qP))).comp fc
    have inner0 : (P∘((e i).symm ∘ g)) 0∈interior K := by
      change P (((e i).symm∘g) 0)∈interior K
      rw [f0]
      exact inner
    have h₁ : ∀ᶠ a : ℝ in 𝓝 (0:ℝ),g a∈(e i).target :=
      gc.continuousAt.tendsto.eventually ((e i).open_target.mem_nhds (g0.symm ▸ yt))
    have h₂ : ∀ᶠ a : ℝ in 𝓝 (0:ℝ),((e i).symm∘g) a∈P.source :=
      fc.tendsto.eventually (P.open_source.mem_nhds (f0.symm ▸ qP))
    have h₃ : ∀ᶠ a : ℝ in 𝓝 (0:ℝ),(P∘((e i).symm ∘ g)) a∈interior K :=
      pc.tendsto.eventually (isOpen_interior.mem_nhds inner0)
    obtain ⟨δ,d,ball⟩ := Metric.mem_nhds_iff.mp (h₁.and (h₂.and h₃))
    have δb : δ/2∈Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith only [d])]
      linarith only [d]
    obtain ⟨wT,wP,hit⟩ := ball δb
    let w := (e i).symm (g (δ/2))
    have dv : c i<(e i w).1 := by
      change c i<(e i ((e i).symm (g (δ/2)))).1
      rw [(e i).right_inv wT]
      change c i<c i+δ/2
      linarith only [d]
    obtain ⟨w',wr,hs⟩ := interior_subset hit
    have ew : w'=w := P.injOn (keep wr) wP hs
    exact (ew ▸ wr) (mem_iUnion.mpr ⟨i,(e i).map_target wT,dv⟩)
  refine ⟨Kc,Kn,?_,?_⟩
  · obtain ⟨q,q₀⟩ := C.nonemptyRim
    obtain ⟨i,is,ic⟩ := (C.zeroSection q.val q.property).mp q₀
    let y := (e i q.val).2
    have eq : (c i,y)=e i q.val := Prod.ext ic.symm rfl
    have tar : (c i,y)∈(e i).target := eq.symm ▸ (e i).map_source is
    exact ⟨_,layer i y tar⟩
  · ext x
    constructor
    · intro fx
      obtain ⟨i,y,Y,_,rfl⟩ := old x fx
      exact mem_iUnion.mpr ⟨i,y,Y,rfl⟩
    · intro xs
      obtain ⟨i,y,Y,rfl⟩ := mem_iUnion.mp xs
      exact layer i y Y

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_original_cut_in_its_real_positive_page_is_connected_and_has_exactly_the_true_comparison_spheres_as_its_frontier
