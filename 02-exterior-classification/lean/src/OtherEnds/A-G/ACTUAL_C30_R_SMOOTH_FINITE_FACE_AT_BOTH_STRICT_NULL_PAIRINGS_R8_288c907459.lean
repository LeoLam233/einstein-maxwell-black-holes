import TOD6_OTHER_END_ACTUAL_ON_THE_ACTUAL_SPACELIKE_FINITE_FACE_EVERY_KERNEL_VECTOR_OF_ITS_OWN_ORIGINAL_AMBIENT_DEFINING_FUNCTION_IS_REALIZED_BY_A_GENUINE_SPACETIME_SECTION_ARC_WITH_THE_EXACT_ORIGINAL_VELOCITY_R6
import TOD6_OTHER_END_ACTUAL_THE_TWO_GENUINE_SELECTED_OUTGOING_NULL_AXES_AT_A_DOUBLE_EDGE_POINT_ARE_OPPOSITELY_TIME_ORIENTED_IN_THE_ORIGINAL_SPACETIME_AND_THEIR_TRUE_PHYSICAL_MIXED_PAIRING_IS_STRICTLY_POSITIVE_R3
import TOD6_OTHER_END_ACTUAL_AN_ACTUAL_SPACETIME_CURVE_THROUGH_THE_CHOSEN_CORNER_WITH_INITIAL_TANGENT_IN_THE_POSITIVE_SPAN_OF_ITS_TWO_NATIVE_OUTGOING_AXES_ENTERS_THAT_PARTICULAR_SEPARATED_EXTERIOR_SIDE_FOR_ALL_SHORT_FORWARD_TIMES_R2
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.the_same_true_smoothed_spacelike_finite_face_at_a_selected_corner_supplies_its_own_actual_inward_level_arc_remaining_in_that_label_and_paired_strictly_with_both_outgoing_axes
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))) (side K:Set M)
    (own:∀ᶠ q in 𝓝 p,let r:=D.frame.symm (extChartAt STModel p q-extChartAt STModel p p)
      q∈side ↔ D.lowerSpatialContinuation r.2<r.1 ∧ r.1<D.upperSpatialContinuation r.2)
    (ρ:M→ℝ) (sρ:ContMDiffAt STModel RModel ∞ ρ p) (ρ0:ρ p=0)
    (sectionAt:∀ᶠ q in 𝓝 p,ρ q=0↔q∈K)
    (sign:∀v:TVec p,FutureCausal H.g H.timeDirection p v→@LT.lt ℝ _ 0 (mfderiv STModel RModel ρ p v)):
    let G:=coordTensor H.g p
    let z:=extChartAt STModel p p
    let n:=originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)
    let h:=originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)
    let k:=chartBackward p p (-chartGradient G h z)
    let l:=chartBackward p p (chartGradient G n z)
    ∃(W:TVec p)(u:ℝ→M),u 0=p ∧ ContMDiffAt RModel STModel ∞ u 0 ∧ HEq (velocity u 0) W ∧
      0<H.g p k W ∧ 0<H.g p l W ∧ (∀ᶠ t in 𝓝 (0:ℝ),u t∈K) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ),u t∈K∩side:=by
  intro G z n h k l
  let U:= -chartGradient G h z
  let L:=chartGradient G n z
  let N:TVec p→L[ℝ]ℝ:=mfderiv STModel RModel ρ p
  obtain ⟨k0,l0,kf,lf,cmp⟩:=D.the_two_selected_native_outgoing_corner_axes_are_physically_future_and_past_null_for_the_actual_original_time_direction_and_have_strictly_positive_cross_pairing future
  let a:ℝ:= -(N l)
  let b:ℝ:=N k
  have ap:0<a:=by
    have eq:0<N (-l):=sign (-l) lf
    rw [map_neg] at eq;exact eq
  have bp:0<b:=sign k kf
  let W:=a • k+b • l
  have tangent:N W=0:=by change N (a • k+b • l)=0;rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul];dsimp [a,b];ring
  obtain ⟨u,u0,us,uj,zero⟩:=a_true_ambient_finite_section_with_regular_defining_function_realizes_each_physical_vector_in_its_kernel_by_an_original_smooth_arc_of_the_very_same_section p K ρ W k sρ ρ0 sectionAt tangent bp.ne'
  have lift:chartBackward p p (a • U+b • L)=W:=by change chartBackward p p (a • U+b • L)=a • (chartBackward p p U)+b • (chartBackward p p L);rw [map_add,map_smul,map_smul]
  have inside:=D.every_genuine_physical_curve_with_positive_span_of_its_two_true_outgoing_initial_axes_enters_the_same_selected_exterior_label_for_every_sufficiently_short_positive_time future side own a b ap bp u u0 (us.mdifferentiableAt (by simp)) (uj.trans (heq_of_eq lift.symm))
  have nk:H.g p k k=0:=k0
  have nl:H.g p l l=0:=l0
  have posPair:0<H.g p k l:=cmp
  have sym:H.g p l k=H.g p k l:=by obtain ⟨R,form⟩:=H.lorentz p;rw [form l k,form k l];simp only [mul_comm]
  refine ⟨W,u,u0,us,uj,?_,?_,zero,?_⟩
  · change 0<H.g p k (a • k+b • l)
    rw [map_add,map_smul,map_smul]
    change 0<a*H.g p k k+b*H.g p k l
    rw [nk,mul_zero,zero_add];exact mul_pos bp posPair
  · change 0<H.g p l (a • k+b • l)
    rw [map_add,map_smul,map_smul]
    change 0<a*H.g p l k+b*H.g p l l
    rw [nl,mul_zero,add_zero,sym];exact mul_pos ap posPair
  · exact (zero.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).and inside
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_same_true_smoothed_spacelike_finite_face_at_a_selected_corner_supplies_its_own_actual_inward_level_arc_remaining_in_that_label_and_paired_strictly_with_both_outgoing_axes
