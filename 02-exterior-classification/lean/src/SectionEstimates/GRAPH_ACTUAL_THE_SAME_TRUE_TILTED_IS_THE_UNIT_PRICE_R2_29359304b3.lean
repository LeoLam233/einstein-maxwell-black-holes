import TOD4_GRAPH_ACTUAL_TILTED_PHYSICAL_NORMAL_UNIT
import TOD4_GRAPH_ACTUAL_TILTED_NATIVE_SHAPE_PRODUCER
import TOD4_GRAPH_ACTUAL_WRITTEN_INDUCED_METRIC_R2
import TOD4_GRAPH_ACTUAL_VERTICAL_APPENDIX_FULL_JET_R4

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 5700000 in
/-- The frozen-slope graph normal of the original written
divergence is unit and orthogonal to the physical immersion
of the same height. It is not an independently normalized
covector chosen after extracting the tilted limit. -/
theorem actualGraph_same_tilted_vertical_pressure_pays_the_unit_normal_and_orthogonality_of_the_true_height
    (G : Cov2) (u : SpaceModel→ℝ) (x : SpaceModel) (d : DifferentiableAt ℝ u x) :
    let j := actualStationaryGraphWrittenInclusion u
    let z := j x
    let p := actualGraphVerticalPhysicalSlope u
    let N := stationaryGraphNormalCoord G p z
    (G z).transpose=G z → IsUnit (G z).det →
    ((G z)⁻¹).transpose=(G z)⁻¹ →
    0<stationaryGraphPressure G p z →
    chartB G z N N= -1 ∧
      ∀ v,chartB G z N (fderiv ℝ j x v)=0 := by
  intro j z p N sym det invSym press
  refine ⟨actualGraph_written_same_physical_normal_is_unit G p z sym det invSym press,?_⟩
  intro v
  let q := fderiv ℝ u x
  let t := actualAxisRepack.symm (q v,v)
  have read : fderiv ℝ j x v=t := actualStationaryGraph_written_tangent u x v d
  rw [read,actualGraph_written_same_physical_normal_lowering G p z sym det t]
  have pRead (i : Ix3) : p z i=q (endUnitAxis i) := by
    change horizonWrittenDualVector (fderiv ℝ u (actualAxisRepack (actualAxisRepack.symm (u x,x))).2) i=_
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change (actualGraphFullJetDisplay u x).2.2 i=q (endUnitAxis i)
    exact actualGraph_same_regraph_actual_slope_in_Appendix_axis u x i
  have t0 : t 0=q v := rfl
  have ts (i : Ix3) : t i.succ=v i := rfl
  have S : (∑ i : Ix3,q (endUnitAxis i)*v i)=q v := by
    have A := congrArg q (sum_smul_endUnitAxis v)
    rw [map_sum] at A
    simpa only [map_smul,smul_eq_mul,mul_comm] using A
  change -(∑ i : Ix4,actualFillingTimeGraphConormal (p z) i*t i)/
    Real.sqrt (stationaryGraphPressure G p z)=0
  rw [Fin.sum_univ_succ]
  have E : (∑ i : Ix3,actualFillingTimeGraphConormal (p z) i.succ*t i.succ)=
      -(∑ i : Ix3,q (endUnitAxis i)*v i) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (-p z i)*t i.succ=_
    rw [pRead,ts,neg_mul]
  rw [E,S]
  change -(1*t 0+-q v)/_ = 0
  rw [t0,one_mul,add_neg_cancel,neg_zero,zero_div]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_same_tilted_vertical_pressure_pays_the_unit_normal_and_orthogonality_of_the_true_height
