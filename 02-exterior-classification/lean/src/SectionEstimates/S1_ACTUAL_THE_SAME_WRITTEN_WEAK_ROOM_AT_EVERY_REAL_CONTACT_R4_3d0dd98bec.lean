import TOD4_TOD5_S1_ACTUAL_ONE_RAW_CENTERED_TRUE_WEAK_HEIGHT_DELIVERS_A_STRUCTURED_CANONICAL_CONTACT_ROOM_WITH_ITS_EXACT_OLD_ANCHOR_R8

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
noncomputable section

variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 5900000 in
/-- Keep the original written height, closed visible base,
both real endpoint functions and physical clock interval
jointly. At a collapsed interval the endpoint bounds
follow from the density of the positive gap and continuity
of the same old canonical height, not from an extension. -/
theorem _root_.EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_same_native_closed_height_pays_its_exact_endpoint_bounds_and_nearby_physical_product
    {H : ClassificationInput (M:=M) (S:=S)} {π : X→M} {V : (q : M)→TVec q}
    {U : Set X} {φ : ℝ×X→X} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r} {τ : X→ℝ}
    {E P T : Set X} {D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))}
    {e : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel}
    {W : ActualS1ShortClosedWeakRoom U φ r A τ id D P T E}
    (N : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E P T D e W) :
    let u := W.h∘e.symm
    let C := N.Z∩{y|N.lo y≤N.hi y}
    let B := N.Z∩{y|N.lo y<N.hi y}
    IsOpen B∧ContinuousOn u C∧C⊆closure B∧(∀ x∈C,N.lo x≤u x∧u x≤N.hi x)∧
    ∀ x∈C,∃ a>0,∃ b>0,ball x a⊆N.Z∧closedBall (u x,x) b⊆W.J×ˢN.Z∧
      ∀ y∈ball x a∩C,(u y,y)∈closedBall (u x,x) b := by
  intro u C B
  have wread (x : SpaceModel) (X : x∈N.Z) :
      e.symm x∈W.O∧e (e.symm x)=x := by
    refine ⟨?_,e.right_inv (N.ZE X)⟩
    rw [N.Oread]
    exact ⟨x,X,rfl⟩
  have sub : W.O⊆e.source := by
    rw [N.Oread]
    rintro _ ⟨x,X,rfl⟩
    exact e.map_target (N.ZE X)
  have readC (x : SpaceModel) (X : x∈C) : e.symm x∈closure D∩W.O := by
    obtain ⟨O,J⟩ := wread x X.1
    have D := (N.visible _ O).2
    rw [J] at D
    exact ⟨D.mpr X.2,O⟩
  have readB (x : SpaceModel) (X : x∈B) : e.symm x∈D∩W.O := by
    obtain ⟨O,J⟩ := wread x X.1
    have D := (N.visible _ O).1
    rw [J] at D
    exact ⟨D.mpr X.2,O⟩
  have Bo : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    intro x X
    have A := (N.lo_smooth.continuousOn x X.1).continuousAt (N.Zo.mem_nhds X.1)
    have H := (N.hi_smooth.continuousOn x X.1).continuousAt (N.Zo.mem_nhds X.1)
    exact (N.Zo.eventually_mem X.1).and (A.eventually_lt H X.2)
  have BC : B⊆C := fun x X=>⟨X.1,(show N.lo x<N.hi x from X.2).le⟩
  have uC : ContinuousOn u C := W.hC.comp (e.continuousOn_symm.mono (fun _ X=>N.ZE X.1)) readC
  have small (x : SpaceModel) (X : x∈C) : x∈closure B := by
    let y := e.symm x
    have Y := readC x X
    have ex : e y=x := (wread x X.1).2
    have ce : ContinuousAt e y := e.continuousOn.continuousAt (e.open_source.mem_nhds (sub Y.2))
    apply mem_closure_iff_nhds.mpr
    intro N' Ne
    have HN : e ⁻¹' N'∈𝓝 y := ce.tendsto (ex.symm ▸ Ne)
    have HZ : e ⁻¹' N.Z∈𝓝 y := ce.tendsto (N.Zo.mem_nhds (ex.symm ▸ X.1))
    obtain ⟨z,ZZ,ZD⟩ := mem_closure_iff_nhds.mp Y.1 _
      (inter_mem (W.Oo.mem_nhds Y.2) (inter_mem HN HZ))
    have ev := (N.visible z ZZ.1).1.mp ZD
    exact ⟨e z,ZZ.2.1,ZZ.2.2,ev⟩
  have positive (x : SpaceModel) (X : x∈B) : N.lo x≤u x∧u x≤N.hi x := by
    have I := ((W.positive _ (readB x X)).2.2).1
    have write := N.ends (e.symm x)
    rw [(wread x X.1).2] at write
    rw [write.1,write.2] at I
    exact I
  have bounds (x : SpaceModel) (X : x∈C) : N.lo x≤u x∧u x≤N.hi x := by
    let _ : (𝓝[B] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (small x X)
    have lo : Tendsto N.lo (𝓝[B] x) (𝓝 (N.lo x)) := ((N.lo_smooth.continuousOn x X.1).continuousAt (N.Zo.mem_nhds X.1)).tendsto.mono_left nhdsWithin_le_nhds
    have hi : Tendsto N.hi (𝓝[B] x) (𝓝 (N.hi x)) := ((N.hi_smooth.continuousOn x X.1).continuousAt (N.Zo.mem_nhds X.1)).tendsto.mono_left nhdsWithin_le_nhds
    have q : Tendsto u (𝓝[B] x) (𝓝 (u x)) := ((uC x X).mono BC).tendsto
    have seen : ∀ᶠ y in 𝓝[B] x,y∈B := self_mem_nhdsWithin
    exact ⟨le_of_tendsto_of_tendsto lo q (seen.mono (fun y Y=>(positive y Y).1)),
      le_of_tendsto_of_tendsto q hi (seen.mono (fun y Y=>(positive y Y).2))⟩
  refine ⟨Bo,uC,small,bounds,?_⟩
  intro x X
  have xJ : (u x,x)∈W.J×ˢN.Z := ⟨N.heightInClock _ (readC x X),X.1⟩
  have OC := W.Jo.prod N.Zo
  obtain ⟨b,b₀,bJ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (OC.mem_nhds xJ)
  let F := fun y : SpaceModel=>(u y,y)
  have FC : ContinuousWithinAt F C x := (uC x X).prodMk continuousAt_id.continuousWithinAt
  have Fnear := FC.tendsto.eventually (ball_mem_nhds (u x,x) b₀)
  have Fnear' : ∀ᶠ y in 𝓝 x,y∈C→F y∈ball (u x,x) b := eventually_nhdsWithin_iff.mp Fnear
  have Bnear := Fnear'.and (N.Zo.eventually_mem X.1)
  obtain ⟨a,a₀,aQ⟩ := Metric.mem_nhds_iff.mp Bnear
  exact ⟨a,a₀,b,b₀,fun _ Y=>(aQ Y).2,bJ,
    fun y Y=>ball_subset_closedBall ((aQ Y.1).1 Y.2)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.ActualS1WrittenPhysicalWeakRoom.actual_same_native_closed_height_pays_its_exact_endpoint_bounds_and_nearby_physical_product
