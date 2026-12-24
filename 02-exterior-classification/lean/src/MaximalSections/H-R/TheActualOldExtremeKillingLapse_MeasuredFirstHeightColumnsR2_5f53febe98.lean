import C30RTod5TheActualWrittenOldFiniteLapseIsExactlyTheAbsoluteNativeJacobiLapseOnThatSamePhysicalSectionR2
import C30RTod5TheSameActualExtremeOriginalTimeAnglePaysOneTrueLipschitzSlopeAndPressureFloorForAllMeasuredFixedAlphaGraphJetsR2
import C30RTod6TheSameRegularMaximalGraphReadsTheLapseOfItsActualBoostThroughItsOwnRaisedConormalAtEveryFiniteComparisonRadius

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

/-- In the genuine extreme room the full pressure in the nonstationary
maximal equation is the one normalizing the same graph normal. -/
theorem c30rTod5_the_written_old_graph_pressure_is_its_own_native_full_jet_pressure
    (G:Cov2)(h:V→ℝ)(x:V):
    actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay h x)=
      stationaryGraphPressure G (actualGraphVerticalPhysicalSlope h) (actualGraphTiltedRepackImmersion h x):=by
  let z:=actualGraphTiltedRepackImmersion h x
  let q:=(actualGraphFullJetDisplay h x).2.2
  have rwx:(actualAxisRepack z).2=x:=by
    change (actualAxisRepack (actualAxisRepack.symm (h x,x))).2=x
    rw [actualAxisRepack.apply_symm_apply]
  unfold actualGraphNativeFullJetPressure stationaryGraphPressure actualGraphVerticalPhysicalSlope
  change (0-(G z)⁻¹ 0 0+2*(∑ i:Ix3,(G z)⁻¹ 0 i.succ*q i)-
    (∑i:Ix3,∑j:Ix3,(G z)⁻¹ i.succ j.succ*q i*q j))=_
  rw [rwx] <;> rfl

/-- A time leg of order the actual dilation scale and three small
derivatives of the very same physical height pay the old Jacobi lapse.
No estimate of a time-independent substitute graph is involved. -/
theorem c30rTod5_the_same_actual_extreme_lapse_is_bounded_by_its_written_small_time_column_and_all_three_true_height_columns
    (G:Cov2)(h:V→ℝ)(x:V)(T:E)(N ε d m B:ℝ)
    (ε0:0≤ε)(d0:0≤d)(mp:0<m)(B0:0≤B):
    let z:=actualGraphTiltedRepackImmersion h x
    let p:=actualGraphVerticalPhysicalSlope h
    let n:=stationaryGraphNormalCoord G p z
    (G z).transpose=G z→IsUnit (G z).det→
    m≤actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay h x)→
    |T 0|≤ε→‖T‖≤B→
    (∀i:Ix3,|fderiv ℝ h x (endUnitAxis i)|≤d)→
    |N|=|chartB G z n T|→
    |N|≤(ε+d*(3*B))/Real.sqrt m:=by
  intro z p n sym det pr t₀ tB slope eq
  have r:(actualAxisRepack z).2=x:=by
    change (actualAxisRepack (actualAxisRepack.symm (h x,x))).2=x
    rw [actualAxisRepack.apply_symm_apply]
  have ps(i:Ix3):|p z i|≤d:=by
    change |horizonWrittenDualVector (fderiv ℝ h (actualAxisRepack z).2) i|≤d
    rw [r]
    change |(actualGraphFullJetDisplay h x).2.2 i|≤d
    rw [actualGraph_same_regraph_actual_slope_in_Appendix_axis]
    exact slope i
  have gsym(i j:Ix4):G z i j=G z j i:=by
    exact (congrArg (fun P:Matrix Ix4 Ix4 ℝ=>P i j) sym).symm
  have pm:m≤stationaryGraphPressure G p z:=
    (c30rTod5_the_written_old_graph_pressure_is_its_own_native_full_jet_pressure G h x) ▸ pr
  have denp:0<Real.sqrt m:=Real.sqrt_pos.mpr mp
  have den:Real.sqrt m≤Real.sqrt (stationaryGraphPressure G p z):=Real.sqrt_le_sqrt pm
  have rhs0:0≤ε+d*(3*B):=
    add_nonneg ε0 (mul_nonneg d0 (mul_nonneg (by norm_num) B0))
  have col(i:Ix3):|T i.succ|≤B:=by
    have sq:‖T i.succ‖^2≤∑j:Ix4,‖T j‖^2:=
      Finset.single_le_sum (fun j _=>sq_nonneg ‖T j‖) (Finset.mem_univ i.succ)
    have c:‖T i.succ‖≤‖T‖:=by
      rw [PiLp.norm_eq_of_L2]
      exact (Real.sqrt_sq (norm_nonneg (T i.succ))).symm.le.trans (Real.sqrt_le_sqrt sq)
    simpa only [Real.norm_eq_abs] using c.trans tB
  have sum:|∑i:Ix3,p z i*T i.succ|≤d*(3*B):=by
    calc
      _≤∑i:Ix3,|p z i*T i.succ|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑_:Ix3,d*B:=Finset.sum_le_sum (fun i _=>by
        rw [abs_mul]
        exact mul_le_mul (ps i) (col i) (abs_nonneg _) d0)
      _=_:=by norm_num [Ix3,Finset.sum_const,nsmul_eq_mul] <;> ring
  have pairing: -chartB G z n T=(T 0-∑i:Ix3,p z i*T i.succ)/Real.sqrt (stationaryGraphPressure G p z):=
    c30rTod6_pairing_the_native_graph_normal_with_any_original_stationary_column_recovers_its_own_full_graph_conormal
      G p z T gsym det
  calc
    |N|=|-chartB G z n T|:=by rw [abs_neg,eq]
    _=|T 0-∑i:Ix3,p z i*T i.succ|/Real.sqrt (stationaryGraphPressure G p z):=by
      rw [pairing,abs_div,abs_of_pos (denp.trans_le den)]
    _≤(ε+d*(3*B))/Real.sqrt (stationaryGraphPressure G p z):=
      div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add t₀ sum)) (Real.sqrt_nonneg _)
    _≤_:=div_le_div_of_nonneg_left rhs0 denp den

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_written_old_graph_pressure_is_its_own_native_full_jet_pressure
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_extreme_lapse_is_bounded_by_its_written_small_time_column_and_all_three_true_height_columns
