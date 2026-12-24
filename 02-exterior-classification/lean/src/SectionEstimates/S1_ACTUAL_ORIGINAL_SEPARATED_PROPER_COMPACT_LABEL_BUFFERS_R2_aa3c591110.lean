import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_PROJECTION_COMPACT_PREIMAGE_R5
import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_COMPLETION_HAUSDORFF_R9
import TOD4_S1_ACTUAL_OLD_CUT_TRUE_COMPACT_NEIGHBORHOOD_WITHIN_OPEN_R3

open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 1700000 in
/-- Properness of the actual separated projection supplies compact
buffers inside arbitrarily small true label windows. Because the
last shrinking is in the Hausdorff separated source, not in its
ambient image, it also works when another label has the same event. -/
theorem ClassificationInput.actualS1_original_proper_projection_supplies_closed_buffer_in_any_true_label_window
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ (a : L) (V : Set L),IsOpen V→a∈V→
      ∃ Q : Set L,IsCompact Q ∧ IsClosed Q ∧ a∈interior Q ∧ Q⊆V := by
  intro L a V Vo AV
  let _ : T2Space L := H.original_exterior_actual_separated_completion_is_Hausdorff
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace SpaceTimeModel M
  let π := originalActualExteriorSeparatedProjection H.outside
  let σ : L→M := fun x=>x.point
  have σc : Continuous σ := OriginalExteriorSideGerm.point_continuous
  obtain ⟨C,Cc,Ca,_⟩ := exists_compact_subset (isOpen_univ : IsOpen (univ : Set M)) (mem_univ (σ a))
  let S := closure H.outside
  let C' := {x : S | x.val∈C}
  let B := C∩S
  let i : B→S := fun x=>⟨x.val,x.property.2⟩
  have ic : Continuous i := continuous_subtype_val.subtype_mk _
  have eq : i '' (univ : Set B)=C' := by
    ext x
    constructor
    · rintro ⟨p,_,rfl⟩
      exact p.property.1
    · intro X
      exact ⟨⟨x.val,X,x.property⟩,mem_univ _,Subtype.ext rfl⟩
  have Cc' : IsCompact C' := by
    rw [←eq]
    have : CompactSpace B := isCompact_iff_compactSpace.mp (Cc.inter_right isClosed_closure)
    exact isCompact_univ.image ic
  let D := π ⁻¹' C'
  have Dc : IsCompact D := H.original_exterior_actual_separated_projection_compact_preimage C' Cc'
  let _ : CompactSpace ↥D := isCompact_iff_compactSpace.mp Dc
  let W := V ∩ σ ⁻¹' interior C
  have Wo : IsOpen W := Vo.inter (isOpen_interior.preimage σc)
  have aw : a∈W := ⟨AV,Ca⟩
  have WD : W⊆D := fun x X=>(interior_subset : interior C⊆C) X.2
  let a' : D := ⟨a,WD aw⟩
  have Vd : IsOpen (Subtype.val ⁻¹' W : Set D) := Wo.preimage continuous_subtype_val
  obtain ⟨Q,Qc,aq,QQ⟩ := exists_compact_subset Vd (show a'∈Subtype.val ⁻¹' W from aw)
  let P := (Subtype.val : D→L) '' Q
  have Pc : IsCompact P := Qc.image continuous_subtype_val
  obtain ⟨U,Uo,E⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp
    (isOpen_interior : IsOpen (interior Q))
  have U0 : a∈U := by
    have L : a'∈(Subtype.val ⁻¹' U : Set D) := by rw [E]; exact aq
    exact L
  have UP : U∩W⊆P := by
    intro x X
    let y : D := ⟨x,WD X.2⟩
    have h : y∈interior Q := by rw [←E]; exact X.1
    exact ⟨y,interior_subset h,rfl⟩
  exact ⟨P,Pc,Pc.isClosed,mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset ((Uo.inter Wo).mem_nhds ⟨U0,aw⟩) UP),
    by rintro _ ⟨x,X,rfl⟩; exact (QQ X).1⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_proper_projection_supplies_closed_buffer_in_any_true_label_window
