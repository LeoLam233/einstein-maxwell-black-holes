import TOD2_REALIZATION_KN_S0_TRUE_METRIC_REGISTERED_GERM_READ_R12
import TOD2_REALIZATION_KN_S0_ACTUAL_TWO_FIELD_POINT_READ_R3
import TOD2_REALIZATION_KN_S0_ACTUAL_ELECTRIC_PHASE_PULL_R2
import TOD2_REALIZATION_KN_OFFSHELL_ORIENTED_FRAME_FORM_READ_R9
import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_DATA_R13

/-! The registered rotation uses the same actual Maxwell pencil
and prescribed primitive. In the original chart its first real
field is zero; its second is the true corotating pull of dr∧dτ. -/
namespace EMClassification.KNConverse
open Set Filter Function Tod4
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
open EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def seedTrueUnscaledFramePair (P:Parameters) (y:SpaceTimeModel) : Two :=
  let N := knOrientedPhaseCoframe (radialA P (axisRead 1 y)) P.spin (actualKNWrittenS y)
  complexPhysicalPair (N.transpose*originalKNRadialUnitTwo*N) (N.transpose*originalKNAngularUnitTwo*N)

theorem kn_sZero_unscaled_pencil_uses_same_ordered_forms
    (P:Parameters) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P)) :
    actualKNWrittenPencil P.spin y=scaleForm ((knWrittenComplexU P.spin y)^2) (seedTrueUnscaledFramePair P y) := by
  obtain ⟨r0,s0,_,d0,g0⟩ := kn_offshell_actual_written_exterior_positivity P y hy
  let r := axisRead 1 y
  let s := actualKNWrittenS y
  let d := radialDelta P r
  let σ := sigma P r s
  let x := -axisRead 2 y
  obtain ⟨R,Q⟩ := kn_original_actual_coframe_area_pairs P.spin r s d σ s0 d0 g0
  funext i j
  have A := kn_original_actual_pencil_equals_scaled_coframe_forms P.spin r s d σ x
    (by unfold s x actualKNWrittenS;rw [neg_sq]) s0 d0 g0 i j
  rw [kn_actual_positive_chart_pencil_read_exact P.spin y r0 i j]
  dsimp only at R Q A
  rw [R,Q] at A
  unfold scaleForm seedTrueUnscaledFramePair
  exact congrArg (fun z : ℂ => (knWrittenComplexU P.spin y)^2 * z) A.symm

theorem kn_sZero_unscaled_true_real_is_native_radial_area
    (P:Parameters) (y:SpaceTimeModel) :
    let N := knOrientedPhaseCoframe (radialA P (axisRead 1 y)) P.spin (actualKNWrittenS y)
    readRealTwo (seedTrueUnscaledFramePair P) y=N.transpose*actualKNSeedElectricTwo*N := by
  have E : originalKNRadialUnitTwo=actualKNSeedElectricTwo := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [originalKNRadialUnitTwo,actualKNSeedElectricTwo,orthoEM2]
  ext i j
  unfold readRealTwo seedTrueUnscaledFramePair complexPhysicalPair
  rw [E]
  simp [Complex.add_re,Complex.mul_re]

theorem kn_sZero_actual_registered_two_real_fields
    (P:Parameters) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P)) :
    let t := Real.pi/2
    let U := originalU (actualKNWrittenErnst P)
    let w := fun _ : ℝ=>knSeedOriginalPrimitive P.spin
    let Φ := actualKNWrittenPhi P
    let F := actualKNWrittenEM P
    let H := actualKNWrittenCorrected P
    readRealTwo (registeredAngleFirst U Φ F H w t) y=0 ∧
      readRealTwo (registeredAngleSecond U H w t) y=
        actualCoordinatePull (knSeedActualCorotatingChart P.spin) (fun _=>actualKNSeedElectricTwo) y := by
  let t := Real.pi/2
  let U := originalU (actualKNWrittenErnst P)
  let w := fun _ : ℝ=>knSeedOriginalPrimitive P.spin
  let r := axisRead 1 y
  let s := actualKNWrittenS y
  let σ := sigma P r s
  have u : U y=knWrittenComplexU P.spin y := kn_actual_written_Ernst_originalU P y
  have hD : Complex.normSq (U y)=σ⁻¹ := by
    rw [u]
    exact (kn_sZero_same_actual_sigma_is_density P y hy).1
  have σ0 : 0<σ := (kn_offshell_actual_written_exterior_positivity P y hy).2.2.2.2
  have U0 : U y≠0 := by
    apply Complex.normSq_pos.mp
    rw [hD]
    exact inv_pos.mpr σ0
  have p0 := kn_sZero_unscaled_pencil_uses_same_ordered_forms P y hy
  have ph : actualKNWrittenPhi P y=(P.charge:ℂ)*U y := by unfold actualKNWrittenPhi;rw [u]
  have hF : actualKNWrittenEM P y=scaleForm P.charge (scaleForm ((U y)^2) (seedTrueUnscaledFramePair P y)) := by
    unfold actualKNWrittenEM
    rw [p0,u]
  have hH : actualKNWrittenCorrected P y=scaleForm (-2) (scaleForm ((U y)^2) (seedTrueUnscaledFramePair P y)) := by
    unfold actualKNWrittenCorrected
    rw [p0,u]
  obtain ⟨F,H⟩ := kn_sZero_actual_real_two_field_point_read U (actualKNWrittenPhi P)
    (actualKNWrittenEM P) (actualKNWrittenCorrected P) (seedTrueUnscaledFramePair P) w
    P.charge y U0 ph hF hH
  refine ⟨F,H.trans ?_⟩
  have jD : registeredAngleD U t y=σ⁻¹ := by
    unfold registeredAngleD
    rw [kn_sZero_actual_angle_uses_U,hD]
  have w0 : w t y=knSeedRankOnePrimitive P.spin s σ :=
    kn_sZero_own_primitive_matches_rank_canonical_slots P y hy
  rw [hD,jD,w0,kn_sZero_unscaled_true_real_is_native_radial_area,
    kn_sZero_actual_electric_phase_point_pull _ _ _ _ σ0.ne' rfl]
  unfold actualCoordinatePull
  rw [kn_sZero_actual_corotating_jacobian]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_sZero_unscaled_pencil_uses_same_ordered_forms
#print axioms EMClassification.KNConverse.kn_sZero_actual_registered_two_real_fields
