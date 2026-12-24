import TOD4_TOD5_S1_ACTUAL_THE_COPIED_ORIGINAL_OPEN_DOC_IS_EXACTLY_ITS_OWN_PHYSICAL_SIDE_IN_THE_TRUE_LABEL_PROJECTION_ROOM_R4
import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_ALL_CLOSURE_ATLAS_WINDOW
import TOD6_HORIZON_ACTUAL_SEPARATED_LOCAL_PROJECTION_JOINT_LIFT_R3

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 2700000 in
/-- The copied DOC reads the interior, ordinary, or corner
side attached to the very same raw H-label. The persistent
original branch chart is produced from H at that label;
one can use any equivalent physical signed representative
of its side germ in the actual temporal product. -/
theorem ClassificationInput.actualS1_first_copy_detects_any_true_physical_representative_of_the_same_raw_original_label
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ (K : Set L) (f : K→M) (_FE : IsEmbedding f)
      (Q : Set M) (_Qo : IsOpen Q) (π : M→M) (_πC : ContinuousOn π Q)
      (_back : ∀ z : K,f z∈Q→π (f z)=z.val.point)
      (e : OpenPartialHomeomorph M M) (_same : EqOn π e e.source)
      (k : K) (_kI : k.val∈interior K) (_kQ : f k∈Q) (_kE : f k∈e.source)
      (S₀ : Set M) (_G : k.val.germ=𝓝[S₀] k.val.point),
      let D₀ := Q∩f '' (Subtype.val ⁻¹' (interior K∩{z : L|z.point∈H.outside}))
      ∀ᶠ x in 𝓝 (f k),x∈e.source∩Q∧(x∈D₀↔π x∈S₀) := by
  intro L K f FE Q Qo π πC back e same k kI kQ kE S₀ G D₀
  have C := original_actual_side_germ_base_point_in_exterior_closure H.outside k.val
  obtain ⟨B⟩ := H.original_exterior_actual_atlas_window_at_all_closure C
  obtain ⟨U,V,W,Uo,Vo,_,dis,VD,_,K₀,kG,pair⟩ :=
    original_actual_persistent_windows_per_label_for_joint H.outside k.val B.U B.V B.W B.openU B.center B.pairing
  obtain ⟨J,JR⟩ := original_actual_persistent_branch_label_lifts_closed_window_reads_point H.outside U V W pair
  have G' : k.val.germ=𝓝[V] k.val.point := by
    obtain ⟨A,aV,aW⟩ := pair k.val.point K₀
    rcases original_local_exterior_any_label_equals_one_of_two_actual_germs H.outside k.val.point A k.val rfl with E|E
    · simpa only [aV] using E.2
    · have F : W∈k.val.germ := by rw [E.2,aW]; exact self_mem_nhdsWithin
      have N : ∅∈k.val.germ := by
        rw [←Set.disjoint_iff_inter_eq_empty.mp dis]
        exact inter_mem kG F
      let _ : NeBot k.val.germ := k.val.germ_neBot
      exact (Filter.empty_notMem _ N).elim
  have V₀ : V =ᶠ[𝓝 k.val.point] S₀ :=
    nhdsWithin_eq_iff_eventuallyEqSet.mp (G'.symm.trans G)
  have V' : ∀ᶠ x in 𝓝 (f k),π x∈V↔π x∈S₀ := by
    have N : Tendsto π (𝓝 (f k)) (𝓝 k.val.point) := by
      rw [←back k kQ]
      exact (πC.continuousAt (Qo.mem_nhds kQ)).tendsto
    exact (N.eventually V₀).mono (fun _ Z=>iff_of_eq Z)
  have T := actualS1_copied_original_open_exterior_reads_its_own_physical_side_in_a_true_label_projection_room
    H.outside U V Uo Vo VD J JR K f FE Q Qo π πC back e same k kI ⟨K₀,kG⟩ kQ kE
  filter_upwards [T,V'] with x X Y
  exact ⟨X.1,X.2.trans Y⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_first_copy_detects_any_true_physical_representative_of_the_same_raw_original_label

