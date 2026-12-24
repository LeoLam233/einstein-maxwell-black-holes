import C30RSeatEndsAtAnActuallyAttainedIntersectionTheWholePositiveAffineAxisOfTheChosenMissingArmIsTheOriginalRayFromThatSameOriginInEveryMaterialObserverGauge
import C30RSeatEndsTheActualDoubleNormalFrameIsIndependentOfTheMovingMarkedRoom
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The sign of the normal on the *actual* material overlap is forced by the
original returning affine geodesic and the same separated exterior side.
The stationary derivative on its own would identify only an unoriented line. -/
theorem the_normalized_signed_phase_of_the_actual_completed_arm_at_zero_is_a_strictly_positive_multiple_of_the_true_selected_original_material_axis_in_every_registration_of_that_same_label
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}(mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (y:edgeOf R.sectionSet)(ordinary:y.val.point∉H.HplusClosed∩H.HminusClosed)
    (m:ActualS1OriginalLabel H)(A:H.ActualDoubleAxisMark m)
    (selected:H.OriginalSignedCutRayOrigin (k y).1 (k y).2 m)(T:ℝ)(tp:0<T)
    (fix:H.actualSeparatedStationaryHomeomorph (orientedStationaryTime (k y).1 T) m=m)
    (u w:ℝ)(up:0<u)(B:ℝ×ℝ)(a:ℝ)(returnSlot:B.2=a⁻¹)
    (aff:ActualAffineRead H (phaseScale u (k y).2)
      (H.stationaryPhase (orientedStationaryTime (k y).1 T) (phaseScale u (k y).2)) B):
    let L:=phaseScale u (k y).2
    let ph:=phaseScale (Real.exp (-w)) (H.originalCenteredAffinePhase L (-(B.1/(a-1))))
    ph.1=m.point ∧ ∃c:ℝ,0<c ∧ ph.2=c • (A.phase (k y).1).2:=by
  classical
  intro L ph
  obtain ⟨old,r,d,b,_,dp,gain,read,bval,_,hA,_,atdom,foot,_,_⟩:=
    the_ordinary_R20_matched_origin_and_every_true_positive_observer_normalization_put_the_whole_completed_axis_on_the_same_original_affine_ray_up_to_one_constant_positive_scale R mk y ordinary m selected T tp fix u w up B aff
  have eq:a=b:=inv_injective (returnSlot.symm.trans (congrArg Prod.snd bval))
  subst b
  have exactPhase:H.originalCenteredAffinePhase L (-(B.1/(a-1)))=phaseScale d⁻¹ (old.phase (k y).1):=by
    rw [hA,←neg_mul]
    exact (actual_read_reverses read).2.2
  have center:old.room.actualAngularLipImmersion 0=m.point:=(old.room.the_true_common_lip_and_its_native_physical_angular_projection_are_smooth_reciprocal_readers_of_exactly_the_selected_double_stratum old.side old.sideRead).1
  have side:m.germ=𝓝[old.side] (old.room.actualAngularLipImmersion 0):=by rw [center];exact old.germ
  obtain ⟨t,pt,comp⟩:=(near_every_actual_separated_bifurcation_origin_the_two_true_smooth_off_center_columns_after_observer_normalization_are_exactly_the_arbitrary_moving_registration_of_the_same_separated_label old).self_of_nhds m center.symm side A |>.1 ((k y).1)
  have val:(old.phase (k y).1).2=t • (A.phase (k y).1).2:=by
    exact comp
  refine ⟨foot,Real.exp (-w)*(d⁻¹*t),mul_pos (Real.exp_pos _) (mul_pos (inv_pos.mpr dp) pt),?_⟩
  change Real.exp (-w) • (H.originalCenteredAffinePhase L (-(B.1/(a-1)))).2=_
  rw [exactPhase]
  change Real.exp (-w) • (d⁻¹ • (old.phase (k y).1).2)=_
  rw [val,smul_smul,smul_smul,mul_assoc]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_normalized_signed_phase_of_the_actual_completed_arm_at_zero_is_a_strictly_positive_multiple_of_the_true_selected_original_material_axis_in_every_registration_of_that_same_label
