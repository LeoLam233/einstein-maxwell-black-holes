import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_DATA_R13
import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_METRIC_REGULAR_R10
import TOD2_REALIZATION_KN_OFFSHELL_POSITIVE_CHART_PENCIL_VALUE_R7
import integration_tod3.StationaryManuscriptOperands

/-! All first-order off-shell matter/Ernst requirements are
supplied by the actual written pencil, not added as assumptions. -/
namespace EMClassification.KNConverse
open Set Filter Function
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
open EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem kn_actual_original_pencil_is_smooth
    (P:Parameters) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P))
    (i j:KIx) :
    ContDiffAt ℝ ∞ (fun z=>actualKNWrittenPencil P.spin z i j) y := by
  have r0 := (kn_offshell_actual_written_exterior_positivity P y hy).1
  have H (i j:KIx) : ContDiffAt ℝ ∞ (fun z=>dSlot (fun w=>knWrittenPotential P.spin w j) z i) y := by
    have d := (kn_actual_written_potential_is_smooth P.spin y r0 j).fderiv_right (m:=∞) (by simp)
    let L := ContinuousLinearMap.apply ℝ ℂ (eAxis i)
    exact L.contDiff.contDiffAt.comp y d
  exact (H i j).sub (H j i)

theorem kn_actual_written_U_is_stationary_on_original_box
    (P:Parameters) :
    translationInvariantOn (eAxis 0) (knWrittenComplexU P.spin) (actualKNPositiveOrientationBox (outer P)) := by
  intro t y hy hz
  rw [kn_actual_written_positive_oriented_U_read,kn_actual_written_positive_oriented_U_read,
    kn_offshell_actual_stationary_axis_unchanged y t 1 (by decide),
    kn_offshell_actual_stationary_axis_unchanged y t 2 (by decide)]

theorem kn_actual_original_pencil_is_stationary
    (P:Parameters) (i j:KIx) :
    translationInvariantOn (eAxis 0) (fun y=>actualKNWrittenPencil P.spin y i j)
      (actualKNPositiveOrientationBox (outer P)) := by
  intro t y hy hz
  have r0 := (kn_offshell_actual_written_exterior_positivity P y hy).1
  have r1 := (kn_offshell_actual_written_exterior_positivity P (y+t • eAxis 0) hz).1
  change actualKNWrittenPencil P.spin (y+t • eAxis 0) i j=actualKNWrittenPencil P.spin y i j
  rw [kn_actual_positive_chart_pencil_read_exact P.spin (y+t • eAxis 0) r1 i j,
    kn_actual_positive_chart_pencil_read_exact P.spin y r0 i j,
    kn_actual_written_U_is_stationary_on_original_box P t y hy hz,
    kn_offshell_actual_stationary_axis_unchanged y t 1 (by decide),
    kn_offshell_actual_stationary_axis_unchanged y t 2 (by decide)]

theorem kn_actual_original_ernst_maxwell_alternating_and_closed
    (P:Parameters) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P)) :
    skew (actualKNWrittenCorrected P y) ∧ skew (actualKNWrittenEM P y) ∧
      dTwo (dChartTwo (actualKNWrittenCorrected P) y)=0 ∧ dTwo (dChartTwo (actualKNWrittenEM P) y)=0 := by
  have r0 := (kn_offshell_actual_written_exterior_positivity P y hy).1
  obtain ⟨C,A⟩ := kn_actual_written_pencil_is_closed_and_alternating P.spin y r0
  have D (i j:KIx) : DifferentiableAt ℝ (fun z=>actualKNWrittenPencil P.spin z i j) y :=
    (kn_actual_original_pencil_is_smooth P y hy i j).differentiableAt (by simp)
  have alt (q:ℂ) : skew (scaleForm q (actualKNWrittenPencil P.spin y)) := by
    intro i j
    unfold scaleForm
    rw [A i j,mul_neg]
  exact ⟨alt (-2),alt P.charge,actual_const_scale_complex_closed _ _ _ D C,
    actual_const_scale_complex_closed _ _ _ D C⟩

theorem kn_actual_original_ernst_maxwell_same_stationary_contractions
    (P:Parameters) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P)) :
    iTwo (realToComplexSlot stationTime) (actualKNWrittenCorrected P y)=chartPotentialOne (actualKNWrittenErnst P) y ∧
    iTwo (realToComplexSlot stationTime) (actualKNWrittenEM P y)=chartPotentialOne (actualKNWrittenPhi P) y := by
  have r0 := (kn_offshell_actual_written_exterior_positivity P y hy).1
  let U := knWrittenComplexU P.spin
  have D : DifferentiableAt ℝ U y := (kn_actual_written_U_smooth_positive_radius P.spin y r0).differentiableAt (by simp)
  have C := kn_actual_written_pencil_contraction_is_original_dU P.spin y r0
  have E : (fun z=>1+(-2:ℂ)*U z)=actualKNWrittenErnst P := by funext z;unfold U actualKNWrittenErnst;ring
  have F : (fun z=>(0:ℂ)+(P.charge:ℂ)*U z)=actualKNWrittenPhi P := by funext z;unfold U actualKNWrittenPhi;simp
  constructor
  · funext i
    unfold actualKNWrittenCorrected
    rw [actual_iTwo_const_scale,C,←E,actual_chartPotentialOne_affine _ _ _ y D]
  · funext i
    unfold actualKNWrittenEM
    rw [actual_iTwo_const_scale,C,←F,actual_chartPotentialOne_affine _ _ _ y D]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_pencil_is_smooth
#print axioms EMClassification.KNConverse.kn_actual_original_pencil_is_stationary
#print axioms EMClassification.KNConverse.kn_actual_original_ernst_maxwell_alternating_and_closed
#print axioms EMClassification.KNConverse.kn_actual_original_ernst_maxwell_same_stationary_contractions
