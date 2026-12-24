import TOD6_OTHER_END_ACTUAL_ON_EACH_ORIGINAL_SELECTED_PHYSICAL_CORNER_THE_FUTURE_UPPER_AND_PAST_LOWER_NULL_AXES_BOTH_ENTER_THE_REAL_POSITIVE_GAP_STRICTLY_AND_ARE_TRANSVERSE_TO_THE_SAME_TRUE_CORNER_SURFACE_R2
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.every_strictly_positive_combination_of_the_two_actual_outgoing_generators_points_into_both_individual_defining_inequalities_of_the_same_original_selected_wedge
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))):
    let G:=coordTensor H.g p
    let z:=extChartAt STModel p p
    let lo:=fderiv ℝ D.lowerSpatialContinuation 0
    let hi:=fderiv ℝ D.upperSpatialContinuation 0
    let n:=originalCornerAmbientConormal D.frame lo
    let h:=originalCornerAmbientConormal D.frame hi
    let k:= -chartGradient G h z
    let l:= chartGradient G n z
    ∀a b:ℝ,0<a→0<b→let W:=D.frame.symm (a • k+b • l)
      0<W.1-lo W.2 ∧ 0<hi W.2-W.1:=by
  intro G z lo hi n h k l
  let km:= -chartGradient G n z
  let B:=chartB G z
  obtain ⟨_,_,nullL,nullK,_,_,lower,upper⟩:=D.actual_corner_continued_height_covectors_are_its_two_signed_null_duals
  obtain ⟨strict,_,_⟩:=D.at_its_true_corner_the_two_outward_null_axes_strictly_increase_the_same_actual_height_gap_instead_of_skimming_the_common_intersection future
  have ls:l= -km:=by dsimp [km,l,n];rw [neg_neg]
  have nK:0<n k:=by
    have nr:n k= -B km k:=lower k
    have ex:B km k<0:=strict
    rw [nr];exact neg_pos.mpr ex
  have nL:n l=0:=by
    have nr:n km= -B km km:=lower km
    rw [ls,map_neg,nr,nullL,neg_zero,neg_zero]
  have hK:h k=0:=by
    have e: -h k=B k k:=upper k
    have ne:B k k=0:=nullK
    linarith
  have hL:h l<0:=by
    have hr: -h km=B k km:=upper km
    have ex:B k km<0:=(chartB_symm H.g H.lorentz p z k km).symm ▸ strict
    rw [ls,map_neg,hr];exact ex
  intro a b ap bp
  let w:=a • k+b • l
  have loP:0<n w:=by
    change 0<n (a • k+b • l)
    rw [map_add,map_smul,map_smul,nL,smul_zero,add_zero,smul_eq_mul];exact mul_pos ap nK
  have hiP:h w<0:=by
    change h (a • k+b • l)<0
    rw [map_add,map_smul,map_smul,hK,smul_zero,zero_add,smul_eq_mul];exact mul_neg_of_pos_of_neg bp hL
  change 0<(D.frame.symm w).1-lo (D.frame.symm w).2 ∧ 0<hi (D.frame.symm w).2-(D.frame.symm w).1
  change (D.frame.symm w).1-hi (D.frame.symm w).2<0 at hiP
  exact ⟨loP,by linarith only [hiP]⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.every_strictly_positive_combination_of_the_two_actual_outgoing_generators_points_into_both_individual_defining_inequalities_of_the_same_original_selected_wedge
