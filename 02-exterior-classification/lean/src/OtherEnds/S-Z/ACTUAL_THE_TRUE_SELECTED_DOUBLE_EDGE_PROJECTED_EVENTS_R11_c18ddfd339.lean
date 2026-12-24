import TOD6_OTHER_END_ACTUAL_C30R_SMOOTH_FINITE_FACE_AT_THE_TRUE_SELECTED_CORNER_HAS_ONE_INWARD_LEVEL_ARC_WITH_BOTH_STRICT_NULL_PAIRINGS_R8
import TOD6_OTHER_END_ACTUAL_NO_TWO_PROJECTED_ENDPOINTS_OF_THE_SAME_ACAUSAL_FINITE_SECTION_EVEN_IF_COINCIDENT_CAN_BE_JOINED_BY_A_NONTRIVIAL_FUTURE_GENERATOR_WITH_AN_ACTUAL_POSITIVE_PAIRING_INWARD_ARC_R5
import TOD6_OTHER_END_ACTUAL_NO_POSITIVE_PAST_GENERATOR_WITH_A_TRUE_INWARD_FINITE_SECTION_ARC_CAN_RETURN_TO_THE_ACAUSAL_CLOSURE_EVEN_AT_THE_SAME_EVENT_R3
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.no_actual_nontrivial_future_or_past_generator_starting_on_the_true_smoothed_double_edge_of_the_selected_finite_section_can_return_to_its_ambient_acausal_closure_even_at_the_same_event
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)}
    (C:Set H.outside) (ac:∀x y:H.outside,x∈C→y∈C→CausalIn H.g H.timeDirection H.outside x y→x=y)
    (γ:ℝ→M) (D:H.OriginalOneSideCornerJetBox (γ 0))
    (future:FutureTimelike H.g H.timeDirection (γ 0) (chartBackward (γ 0) (γ 0) (D.frame (1,0)))) (side K:Set M)
    (own:∀ᶠ q in 𝓝 (γ 0),let r:=D.frame.symm (extChartAt STModel (γ 0) q-extChartAt STModel (γ 0) (γ 0))
      q∈side ↔ D.lowerSpatialContinuation r.2<r.1 ∧ r.1<D.upperSpatialContinuation r.2)
    (old:∀ᶠ q in 𝓝 (γ 0),q∈K→q∈side→q∈Subtype.val '' C)
    (ρ:M→ℝ) (smooth:ContMDiffAt STModel RModel ∞ ρ (γ 0)) (ρ0:ρ (γ 0)=0)
    (sheet:∀ᶠ q in 𝓝 (γ 0),ρ q=0↔q∈K)
    (sign:∀v:TVec (γ 0),FutureCausal H.g H.timeDirection (γ 0) v→@LT.lt ℝ _ 0 (mfderiv STModel RModel ρ (γ 0) v))
    (regular:MDifferentiableAt RModel STModel γ 0)(ct:ContinuousOn γ (Icc (0:ℝ) 1)):
    let p:=γ 0
    let G:=coordTensor H.g p
    let z:=extChartAt STModel p p
    let n:=originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)
    let h:=originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)
    let k:=chartBackward p p (-chartGradient G h z)
    let l:=chartBackward p p (chartGradient G n z)
    ((∃a:ℝ,0<a ∧ velocity γ 0=a • k) ∧ (∀t∈Ioo (0:ℝ) 1,MDifferentiableAt RModel STModel γ t ∧ FutureCausal H.g H.timeDirection (γ t) (velocity γ t)) ∨
      (∃a:ℝ,0<a ∧ velocity γ 0=a • l) ∧ (∀t∈Ioo (0:ℝ) 1,MDifferentiableAt RModel STModel γ t ∧ FutureCausal H.g H.timeDirection (γ t) (-(velocity γ t))))→
      γ 1∉closure (Subtype.val '' C):=by
  intro p G z n h k l marked
  obtain ⟨W,u,u0,us,uj,wk,wl,_,tr⟩:=D.the_same_true_smoothed_spacelike_finite_face_at_a_selected_corner_supplies_its_own_actual_inward_level_arc_remaining_in_that_label_and_paired_strictly_with_both_outgoing_axes future side K own ρ smooth ρ0 sheet sign
  have ut:Tendsto u (𝓝[>] (0:ℝ)) (𝓝 p):=by simpa only [u0] using us.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have actual:∀ᶠ t:ℝ in 𝓝[>] 0,u t∈Subtype.val '' C:=by
    filter_upwards [tr,ut.eventually old] with t pair keep
    exact keep pair.1 pair.2
  obtain ⟨kn,ln,kf,lf,_⟩:=D.the_two_selected_native_outgoing_corner_axes_are_physically_future_and_past_null_for_the_actual_original_time_direction_and_have_strictly_positive_cross_pairing future
  have nk:H.g p k k=0:=kn
  have nl:H.g p l l=0:=ln
  have fk:H.g p k (H.timeDirection p)<0:=kf.2
  have fL:FutureCausal H.g H.timeDirection p (-l):=lf
  have pk:0<H.g p k W:=wk
  have pl:0<H.g p l W:=wl
  rcases marked with ⟨⟨a,ap,j⟩,axis⟩|⟨⟨a,ap,j⟩,axis⟩
  · apply H.no_nondegenerate_original_future_null_generator_with_a_true_inward_finite_section_arc_of_positive_pairing_can_end_anywhere_in_the_closure_of_the_same_acausal_section_even_at_its_own_start C ac γ u u0 W (us.mdifferentiableAt (by simp)) uj regular ct axis
    · rw [j];simp only [map_smul,smul_apply,smul_eq_mul]
      change a*(a*H.g p k k)=0
      rw [nk,mul_zero,mul_zero]
    · rw [j];simpa only [map_smul,smul_apply,smul_eq_mul] using mul_neg_of_pos_of_neg ap fk
    · rw [j];simpa only [map_smul,smul_apply,smul_eq_mul] using mul_pos ap pk
    · exact actual.mono fun _ q _=>q
  · apply H.no_positive_past_null_segment_with_a_true_inward_arc_of_the_same_finite_section_and_strict_physical_pairing_connects_two_projected_points_of_its_acausal_closure_even_when_the_events_coincide C ac γ u u0 W (us.mdifferentiableAt (by simp)) uj regular ct axis
    · rw [j];simp only [map_smul,smul_apply,smul_eq_mul]
      change a*(a*H.g p l l)=0
      rw [nl,mul_zero,mul_zero]
    · rw [j,←smul_neg];obtain ⟨g0,f⟩:=fL
      constructor
      · simpa only [map_smul,smul_apply,smul_eq_mul,mul_assoc] using mul_nonpos_of_nonneg_of_nonpos ap.le (mul_nonpos_of_nonneg_of_nonpos ap.le g0)
      · simpa only [map_smul,smul_apply,smul_eq_mul] using mul_neg_of_pos_of_neg ap f
    · rw [j];simpa only [map_smul,smul_apply,smul_eq_mul] using mul_pos ap pl
    · exact actual.mono fun _ q _=>q
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.no_actual_nontrivial_future_or_past_generator_starting_on_the_true_smoothed_double_edge_of_the_selected_finite_section_can_return_to_its_ambient_acausal_closure_even_at_the_same_event
