import C30RSeatSpin.OriginalPhysicalTheTrueFiniteMaterialTimeAxisAndItsOwnUnitGraphNormalFixThePositiveObservedAngleWithoutAnotherTimeHandR2
import C30RTod5TheTrueWrittenAffineClockMeasuresItsExactInverseTimeEntryAndEveryActualComparisonMargin

/-! The actual normalized meridian comparison gives the canonical
pressure normal, its two strict time slots and its measured upper
angle. All three true tangent orthogonalities and the positive
observer angle therefore come from the very same material room. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

theorem c30rTod2_the_actual_canonical_material_meridian_normal_and_its_strict_time_entries_pay_every_positive_measured_angle_input_on_the_same_true_roof
    (G : Cov2) (h : V→ℝ) (x : V) (m : ℝ) (hd : DifferentiableAt ℝ h x) :
    let j := actualGraphTiltedRepackImmersion h
    let z := j x
    let n := stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h) z
    IsUnit (G z).det → (G z).transpose=G z →
    (∃ L:E≃L[ℝ]E,∀ a b,chartB G z a b=graphMinkowskiPair (L a) (L b)) →
    G z 0 0<0 → (G z)⁻¹ 0 0<0 →
    0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope h) z →
    -chartB G z n (graphActualTemporalObserver G (axisRead 0) z)≤m →
    0<graphActualClockSquare G (axisRead 0) z ∧
    chartB G z n n= -1 ∧
    (∀ v,chartB G z n (fderiv ℝ j x v)=0) ∧
    -chartB G z n (graphActualTemporalObserver G (axisRead 0) z)∈Ioc 0 m := by
  intro j z n inv sym lor time cov P bound
  obtain ⟨L,read⟩:=lor
  let f := actualGraphVerticalPhysicalSlope h
  let p := stationaryGraphPressure G f z
  have clock : 0<graphActualClockSquare G (axisRead 0) z := by
    rw [c30rTod5_the_actual_affine_time_covector_has_exactly_the_negative_inverse_time_slot_of_its_written_physical_metric]
    exact neg_pos.mpr cov
  have e := (c30rEveryTangentReadsRaisedNormal G f z sym P).1
  have unit : chartB G z n n= -1 := e
  have col : chartB G z (eAxis 0) (eAxis 0)<0 := (chartB_axes G z 0 0).symm ▸ time
  have y : (actualAxisRepack z).2=x := by
    change (actualAxisRepack (actualAxisRepack.symm (h x,x))).2=x
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have row : f z=(fun i=>fderiv ℝ h x (endUnitAxis i)) := by
    funext i
    rw [show f z i=fderiv ℝ h (actualAxisRepack z).2 (endUnitAxis i) from
      actualGraph_same_regraph_actual_slope_in_Appendix_axis h (actualAxisRepack z).2 i,y]
  have axis : actualAxisRepack.symm ((1:ℝ),(0:V))=eAxis 0 := by
    apply actualAxisRepack.injective
    rw [ContinuousLinearEquiv.apply_symm_apply,actual_axisRepack_axis0]
  have future : chartB G z n (eAxis 0)<0 := by
    change chartB G z (stationaryGraphNormalCoord G f z) (eAxis 0)<0
    rw [←axis,actualGraph_written_same_physical_normal_lowering G f z sym inv,row,
      c30rLead14_actual_graph_conormal_coordinates_read_native_derivative,map_zero,sub_zero,neg_div,one_div]
    exact neg_neg_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr P))
  have orth (v : V) : chartB G z n (fderiv ℝ j x v)=0 := by
    change chartB G z (stationaryGraphNormalCoord G f z) (fderiv ℝ j x v)=0
    rw [actualGraph_same_tilted_repack_immersion_true_differential h x v hd,
      actualGraph_written_same_physical_normal_lowering G f z sym inv,row,
      c30rLead14_actual_graph_conormal_coordinates_read_native_derivative,sub_self,neg_zero,zero_div]
  exact ⟨clock,unit,orth,
    c30rTod2_the_same_true_finite_material_time_axis_orients_its_actual_graph_normal_and_pays_the_positive_measured_clock_angle
      G z n L sym read inv clock col unit future m bound⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_actual_canonical_material_meridian_normal_and_its_strict_time_entries_pay_every_positive_measured_angle_input_on_the_same_true_roof
