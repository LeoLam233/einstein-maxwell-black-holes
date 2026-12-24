import TOD6_OTHER_END_ACTUAL_THE_FULL_ACTUAL_KILLING_FLOW_BETWEEN_TWO_ORIGINAL_GENERATOR_ROOMS_PRESERVES_THEIR_EXACT_RADIAL_ZERO_FACE_AND_ITS_NATIVE_JACOBIAN_IS_THE_ORIGINAL_PUSHFORWARD_R3
import TOD6_OTHER_END_ACTUAL_THE_EXACT_GENUINE_ZERO_FACE_OF_ANY_REAL_FOLIATION_COORDINATE_CHANGE_FORCES_ITS_RADIAL_DERIVATIVE_TO_VANISH_ON_THE_ACTUAL_SCREEN_AND_READS_THE_TRUE_TWO_ANGULAR_DERIVATIVES_R4
import TOD6_OTHER_END_ACTUAL_THE_TWO_TRUE_ANGULAR_COLUMNS_AND_THE_CLOCK_COLUMN_OF_AN_ACTUAL_NORMALIZED_NULL_FOLIATION_ARE_READ_BACK_BY_ITS_RECIPROCAL_MANIFOLD_JACOBIAN_AND_HAVE_THE_ORIGINAL_SCREEN_METRIC_R6
import TOD6_OTHER_END_ACTUAL_THE_TRUE_STATIONARY_ISOMETRY_BETWEEN_ANY_TWO_ORDINARY_NULL_FOLIATION_ROOMS_HAS_ITS_OWN_C2_TRANSVERSE_TWO_LABEL_TRANSITION_INDEPENDENT_OF_GENERATOR_TIME_ON_A_COMMON_BOX_R5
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

theorem OriginalNormalizedSmoothNullLeafRoom.every_true_Killing_translation_induces_a_two_label_Jacobian_preserving_the_original_physical_screen_pairing_at_its_actual_source_and_target
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (A:OriginalNormalizedSmoothNullLeafRoom H p)
    (s:ℝ) (B:OriginalNormalizedSmoothNullLeafRoom H (H.flow.eval s p)):
    let F:=A.toOriginalActualOrdinaryNullLeafRoom.stationaryScreenTransition B.toOriginalActualOrdinaryNullLeafRoom s
    ∀u v:ℝ×ℝ,
      (fderiv ℝ F 0 u).1*(fderiv ℝ F 0 v).1+(fderiv ℝ F 0 u).2*(fderiv ℝ F 0 v).2=u.1*v.1+u.2*v.2:=by
  intro F
  let I:=𝓘(ℝ,OriginalGeneratorTubeParameters)
  let Z:=B.read ∘ H.flow.eval s ∘ A.toPhysical
  let T:=fun b:ℝ×ℝ=>mfderiv I STModel A.toPhysical 0 (0,(b,0))
  let V:=fun b:ℝ×ℝ=>mfderiv STModel STModel (H.flow.eval s) p (T b)
  let R:=fun z:TVec (H.flow.eval s p)=>mfderiv STModel I B.read (H.flow.eval s p) z
  obtain ⟨_,zd,face,jet⟩:=A.toOriginalActualOrdinaryNullLeafRoom.the_actual_ambient_stationary_foliation_chart_change_carries_the_genuine_zero_face_exactly_and_its_derivative_is_the_original_stationary_pushforward_with_the_two_native_chart_derivatives s B.toOriginalActualOrdinaryNullLeafRoom
  have germ:∀ᶠ n in 𝓝 (0:OriginalGeneratorTubeParameters),n.2.2=0→(Z n).2.2=0:=face.mono fun _ h=>h.mpr
  have rd:=a_actual_differentiable_native_chart_change_which_preserves_its_radial_zero_face_restricts_on_the_actual_screen_in_both_its_height_and_angular_derivative_rows Z zd germ
  have comp(b:ℝ×ℝ):fderiv ℝ Z 0 (0,(b,0))=R (V b):=jet _
  have ht(b:ℝ×ℝ):(R (V b)).2.2=0:=(congrArg (fun z:OriginalGeneratorTubeParameters=>z.2.2) (comp b)).symm.trans (rd b).1
  have ang(b:ℝ×ℝ):fderiv ℝ F 0 b=(R (V b)).2.1:=(rd b).2.trans (congrArg (fun z:OriginalGeneratorTubeParameters=>z.2.1) (comp b))
  intro u v
  have target:=B.the_true_original_tangent_metric_is_the_Euclidean_bilinear_form_of_the_native_angular_manifold_read_on_the_kernel_of_the_same_true_transverse_height (V u) (V v) (ht u) (ht v)
  have source:=A.the_original_metric_on_the_two_actual_source_columns_of_its_native_angular_screen_is_exactly_the_Euclidean_pairing u v
  have stat:H.g p (T u) (T v)=H.g (H.flow.eval s p) (V u) (V v):=(H.metric_stationary s).2 p (T u) (T v)
  change (fderiv ℝ F 0 u).1*(fderiv ℝ F 0 v).1+(fderiv ℝ F 0 u).2*(fderiv ℝ F 0 v).2=_
  rw [ang u,ang v]
  exact target.symm.trans (stat.symm.trans source)
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.every_true_Killing_translation_induces_a_two_label_Jacobian_preserving_the_original_physical_screen_pairing_at_its_actual_source_and_target
