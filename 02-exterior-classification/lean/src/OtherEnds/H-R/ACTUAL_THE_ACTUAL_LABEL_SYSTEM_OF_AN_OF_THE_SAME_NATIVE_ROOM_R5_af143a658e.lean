import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_ORIGINAL_SPACELIKE_CUT_INTERSECTED_WITH_A_PHYSICAL_NULL_FOLIATION_IS_ONE_GENUINE_SMOOTH_GENERATOR_TIME_GRAPH_OVER_ITS_TWO_SCREEN_LABELS_R3
import TOD6_OTHER_END_ACTUAL_THE_ANGULAR_COORDINATE_AND_GENERATOR_TIME_PRODUCT_RETAINS_THE_EXACT_PHYSICAL_NULL_CLOCK_COLUMN_AS_THE_NATIVE_VELOCITY_OF_ITS_ACTUAL_FIXED_LABEL_CURVE_R4
import TOD6_OTHER_END_ACTUAL_THE_BARE_ORDINARY_PHYSICAL_HORIZON_POSSESSES_ONE_NATIVE_SCREEN_ROOM_WITH_FIXED_OPEN_ALL_ORDERS_SMOOTHNESS_TRUE_METRIC_ROWS_AND_THE_EXACT_SAME_GENERATOR_EQUIVALENCE_R6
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

theorem OriginalNormalizedSmoothNullLeafRoom.the_original_spacelike_cut_has_its_own_smooth_generator_time_as_a_function_of_the_very_same_angular_labels_at_every_actual_local_intersection
    {H:ClassificationInput (M:=M) (S:=S)} {p:M}(A:OriginalNormalizedSmoothNullLeafRoom H p):
    let C:=fun u:(ℝ×ℝ)×ℝ=>A.toPhysical (u.2,(u.1,0))
    ∀ᶠ q in 𝓝 (0:(ℝ×ℝ)×ℝ), C q∈range H.cut.inclusion →
      ∃h:(ℝ×ℝ)→ℝ,h q.1=q.2 ∧ ContDiffAt ℝ ∞ h q.1 ∧ (∀ᶠ u in 𝓝 q,C u∈range H.cut.inclusion↔u.2=h u.1):=by
  let B:=ℝ×ℝ
  let i:=fun u:B×ℝ=>(show OriginalGeneratorTubeParameters from (u.2,(u.1,0)))
  let C:=A.toPhysical ∘ i
  have ins:ContDiff ℝ ∞ i:=contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const)
  have i0:i 0=0:=rfl
  have it:Tendsto i (𝓝 0) (𝓝 0):=i0 ▸ ins.continuous.continuousAt.tendsto
  change ∀ᶠ q in 𝓝 (0:B×ℝ), C q∈range H.cut.inclusion → _
  filter_upwards [it.eventually A.smooth_to,it.eventually A.native_face] with q toM face
  rintro ⟨x,eq⟩
  have reg:ContMDiffAt 𝓘(ℝ,B×ℝ) STModel ∞ C q:=toM.comp q (contMDiffAt_iff_contDiffAt.mpr ins.contDiffAt)
  have jet:=the_time_column_of_a_genuine_joint_spacetime_immersion_is_the_same_physical_velocity_of_its_actual_fixed_label_curve C q.1 q.2 (reg.mdifferentiableAt (by simp))
  have cg:=face.2.2 rfl
  let v:=velocity (fun t:ℝ=>C (q.1,t)) q.2
  have ne:v≠0:=cg.2.1
  have null:H.g (C q) v v=0:=cg.2.2
  apply H.every_true_null_foliation_transverse_to_the_original_spacelike_cut_has_exactly_one_smooth_germ_of_generator_times_above_its_own_angular_coordinates x C q.1 q.2 eq.symm reg
  change mfderiv 𝓘(ℝ,B×ℝ) STModel C q (0,1)≠0 ∧ H.g (H.cut.inclusion x) (mfderiv 𝓘(ℝ,B×ℝ) STModel C q (0,1)) (mfderiv 𝓘(ℝ,B×ℝ) STModel C q (0,1))=0
  change v=mfderiv 𝓘(ℝ,B×ℝ) STModel C q (0,1) at jet
  rw [←jet,eq]
  exact ⟨ne,null⟩
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.the_original_spacelike_cut_has_its_own_smooth_generator_time_as_a_function_of_the_very_same_angular_labels_at_every_actual_local_intersection
