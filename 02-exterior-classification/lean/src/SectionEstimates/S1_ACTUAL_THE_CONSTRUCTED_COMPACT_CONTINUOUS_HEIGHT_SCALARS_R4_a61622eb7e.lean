import TOD4_TOD5_S1_ACTUAL_THE_SAME_CONSTRUCTED_COMPACT_WEAK_GRAPH_HAS_BOTH_ITS_PHYSICAL_WRITTEN_ROOMS_AND_ITS_SECOND_TEMPORAL_CLOCK_R2

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
set_option maxHeartbeats 4700000 in
/-- The old height is a single scalar in the true short quotient.
In every native room, it is exactly that room's weak height
on an open neighborhood of each original closed contact.
Nothing is assigned across an invisible base gap. -/
theorem ActualS1RawCompactGraphWithExactWrittenGerms.actual_old_clock_reads_one_continuous_height_on_the_same_closed_visible_base
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}
    (B : ActualS1RawCompactGraphWithExactWrittenGerms H x sides C) :
    let G := B.core
    let T := actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T
    let p : G.U→Quotient T := Quotient.mk T
    let E := (Subtype.val : G.Q→M) ⁻¹' G.D₀
    let D := p '' (Subtype.val ⁻¹' E)
    let Y : Set (Quotient T) := G.W∩closure D
    Continuous (fun q : Y=>B.τ (G.Γ q).val) := by
  intro G T p E D Y
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨_,W,N,No,qN,NW,⟨phys⟩,same⟩ := B.germs q
  let N' : Set Y := Subtype.val ⁻¹' N
  have N'o : IsOpen N' := No.preimage continuous_subtype_val
  have qN' : q∈N' := qN
  have hC : ContinuousOn (W.h∘(Subtype.val : Y→Quotient T)) N' :=
    W.hC.comp continuous_subtype_val.continuousOn (fun y Y=>⟨y.property.2,NW Y⟩)
  have eq : (fun y : Y=>B.τ (G.Γ y).val)=ᶠ[𝓝 q] W.h∘(Subtype.val : Y→Quotient T) := by
    filter_upwards [N'o.eventually_mem qN'] with y Hy
    have WY : y.val∈closure D∩W.O := ⟨y.property.2,NW Hy⟩
    change B.τ (G.Γ y).val=W.h y.val
    rw [same y Hy,(W.contact _ WY).1]
    exact (W.motion _ WY.2 _ (phys.heightInClock _ WY)).2.1
  exact (hC.continuousAt (N'o.mem_nhds qN')).congr eq.symm

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
set_option maxHeartbeats 4400000 in
/-- The actual finite physical inverse rooms witnessing the
second clock make it continuous on the same compact graph
from which the old height was read. Hence the actual sinh
deformation is a single continuous height on its original
closed visible base before any chartwise smoothing. -/
theorem ActualS1RawCompactGraphWithExactWrittenGerms.actual_second_clock_produces_one_continuous_sinh_deformation_on_the_same_raw_graph
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} (R s : ℝ)
    (B : ActualS1RawCompactGraphWithExactWrittenGerms H x sides (H.actualS1SelectedTruncatedOldClosure x R))
    (clock : ActualS1SameRawSecondClock H x sides R s B.core) :
    let G := B.core
    let T := actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T
    let p : G.U→Quotient T := Quotient.mk T
    let E := (Subtype.val : G.Q→M) ⁻¹' G.D₀
    let D := p '' (Subtype.val ⁻¹' E)
    let Y : Set (Quotient T) := G.W∩closure D
    ∃ τ₂ : G.Q→ℝ,Continuous (fun q : Y=>τ₂ (G.Γ q).val)∧
      ∀ a ε : ℝ,Continuous (fun q : Y=>B.τ (G.Γ q).val-ε*Real.sinh (a*τ₂ (G.Γ q).val)) := by
  classical
  intro G T p E D Y
  unfold ActualS1SameRawSecondClock at clock
  dsimp only at clock
  obtain ⟨_,_,UP,UF,τ₂,J,A,a,U,_,_,_,_,cover,guide,smooth,_,_,_⟩ := clock
  let f : Y→G.Q := fun q=>(G.Γ q).val
  have fc : Continuous f := continuous_subtype_val.comp G.ΓE.continuous
  have c₂ : Continuous (τ₂∘f) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have yG : G.Γ y∈range G.i := G.labelGraph.symm ▸ mem_range_self y
    obtain ⟨z,hz⟩ := yG
    have yy : f y∈range (fun z : G.labels=>(G.i z).val) := ⟨z,congrArg Subtype.val hz⟩
    obtain ⟨j,Jj⟩ := mem_iUnion.mp (cover yy)
    obtain ⟨jJ,yU⟩ := mem_iUnion.mp Jj
    obtain ⟨Uo,sub,_⟩ := guide j jJ
    have S : ContinuousOn (τ₂∘(A j).symm) ((A j) '' U j) := (smooth j jJ).continuousOn
    have C : ContinuousOn ((τ₂∘(A j).symm)∘(A j)) (U j) :=
      S.comp ((A j).continuousOn.mono sub) (fun x X=>⟨x,X,rfl⟩)
    have TC : ContinuousOn τ₂ (U j) := C.congr (fun x X=>congrArg τ₂ ((A j).left_inv (sub X)).symm)
    exact (TC.continuousAt (Uo.mem_nhds yU)).comp fc.continuousAt
  refine ⟨τ₂,c₂,?_⟩
  intro a ε
  exact B.actual_old_clock_reads_one_continuous_height_on_the_same_closed_visible_base.sub
    (continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul c₂)))

end
end EMClassification
#print axioms EMClassification.ActualS1RawCompactGraphWithExactWrittenGerms.actual_old_clock_reads_one_continuous_height_on_the_same_closed_visible_base
#print axioms EMClassification.ActualS1RawCompactGraphWithExactWrittenGerms.actual_second_clock_produces_one_continuous_sinh_deformation_on_the_same_raw_graph
