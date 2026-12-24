import TOD6_OTHER_END_ACTUAL_AT_EVERY_ACTUAL_ORDINARY_HORIZON_EVENT_THE_SAME_NATIVE_NULL_FOLIATION_ROOM_HAS_BOTH_PHYSICAL_CHART_INVERSES_AND_READS_ITS_OWN_TWO_ANGULAR_LABELS_ON_ALL_REAL_NULL_ARCS_R4
import TOD6_OTHER_END_ACTUAL_THE_TRUE_SMOOTH_ORDINARY_NULL_FOLIATION_ROOM_HAS_THE_PHYSICAL_SCREEN_AND_RADICAL_MANIFOLD_COVECTORS_ON_THE_VERY_SAME_CHART_USED_TO_READ_ALL_ORIGINAL_NULL_ARCS_R6
import TOD6_OTHER_END_ACTUAL_EVERY_PAIR_OF_PHYSICAL_VECTORS_IN_THE_TRUE_NULL_TANGENT_HYPERPLANE_IS_PAIRED_BY_THE_EUCLIDEAN_PRODUCT_OF_THEIR_TWO_ACTUAL_ORTHONORMAL_SCREEN_ROWS_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

structure OriginalNormalizedSmoothNullLeafRoom (H:ClassificationInput (M:=M) (S:=S)) (p:M) extends OriginalActualOrdinaryNullLeafRoom H p where
  k : TVec p
  X : TVec p
  Y : TVec p
  nonzero : k≠0
  null : H.g p k k=0
  screen : LightScreen (H.g p) k X Y
  true_rows : ∀v:TVec p,let z:=mfderiv STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) read p v
    z.2.2=H.g p k v ∧ z.2.1=(H.g p X v,H.g p Y v)
  smooth_to : ∀ᶠ q in 𝓝 (0:OriginalGeneratorTubeParameters),ContMDiffAt 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel ∞ toPhysical q
  smooth_read : ∀ᶠ x in 𝓝 p,ContMDiffAt STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) ∞ read x

theorem ClassificationInput.the_original_ordinary_null_sheet_produces_a_genuine_foliation_room_which_is_smooth_on_fixed_open_neighborhoods_and_reads_the_same_actual_screen_metric
    (H:ClassificationInput (M:=M) (S:=S)) (p:M)(ordinary:p∈H.Hplus):Nonempty (OriginalNormalizedSmoothNullLeafRoom H p):=by
  obtain ⟨k,X,Y,Φ,ρ,ne,kn,sc,rows,PAll,RAll,P0,R0,_,_,P2,R2,⟨O,op,mem,arc⟩,inv,face⟩:=
    H.the_original_ordinary_horizon_owns_a_single_full_smooth_spacetime_generator_room_with_its_actual_normalized_physical_screen_covectors_and_its_labels_on_all_true_null_arcs p ordinary
  exact ⟨⟨⟨Φ,ρ,P0,R0,P2,R2,O,op,mem,arc,inv,face⟩,k,X,Y,ne,kn,sc,rows,PAll,RAll⟩⟩

theorem OriginalNormalizedSmoothNullLeafRoom.the_true_original_tangent_metric_is_the_Euclidean_bilinear_form_of_the_native_angular_manifold_read_on_the_kernel_of_the_same_true_transverse_height
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (A:OriginalNormalizedSmoothNullLeafRoom H p) (u v:TVec p)
    (ru:(mfderiv STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) A.read p u).2.2=0)
    (rv:(mfderiv STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) A.read p v).2.2=0):
    let R:=fun z:TVec p=>(mfderiv STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) A.read p z).2.1
    H.g p u v=(R u).1*(R v).1+(R u).2*(R v).2:=by
  let R:=fun z:TVec p=>(mfderiv STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) A.read p z).2.1
  have ku:H.g p A.k u=0:=(A.true_rows u).1.symm.trans ru
  have kv:H.g p A.k v=0:=(A.true_rows v).1.symm.trans rv
  have rows(z:TVec p):R z=(H.g p A.X z,H.g p A.Y z):=(A.true_rows z).2
  change H.g p u v=(R u).1*(R v).1+(R u).2*(R v).2
  rw [rows u,rows v]
  exact H.the_physical_bilinear_form_on_an_actual_null_tangent_hyperplane_is_exactly_the_Euclidean_pairing_of_its_two_genuine_screen_readings p A.k A.X A.Y A.nonzero A.null A.screen u v ku kv
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.the_true_original_tangent_metric_is_the_Euclidean_bilinear_form_of_the_native_angular_manifold_read_on_the_kernel_of_the_same_true_transverse_height
