import TOD4_GRAPH_ACTUAL_VERTICAL_GRAPH_DIVERGENCE_WITH_SOURCE
import integration_tod3.StationaryActualTimeChartBasis

/-! Read the covariant divergence in the fixed four-dimensional
Lorentz chart and its true time/space repack. The regraph source
is now a physical term in the same equation. -/
namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_axisRepack_all_horizontal_axes (i : Ix3) :
    actualAxisRepack (eAxis i.succ)=(0,endUnitAxis i) := by
  apply Prod.ext
  · change (eAxis i.succ) 0=0
    simp [eAxis,(Fin.succ_ne_zero i).symm]
  · ext j
    change (eAxis i.succ) j.succ=endUnitAxis i j
    simp [eAxis,endUnitAxis,eq_comm]

def actualGraphVerticalPhysicalFlux (G : Cov2) (p : GraphSlopeField) (i : Ix4)
    (z : ℝ×SpaceModel) : ℝ :=
  chartVolumeDensity G (actualAxisRepack.symm z)*
    stationaryGraphNormalCoord G p (actualAxisRepack.symm z) i

set_option maxHeartbeats 1850000 in
theorem actualGraph_vertical_native_spacetime_div_is_same_written_inhomogeneous_graph
    (G : Cov2) (p : GraphSlopeField) (u : SpaceModel→ℝ) (y : SpaceModel)
    (hu : DifferentiableAt ℝ u y)
    (hG : MetricJetAt G (actualAxisRepack.symm (actualGraphVerticalRead u y)))
    (hS : (G (actualAxisRepack.symm (actualGraphVerticalRead u y))).transpose=
      G (actualAxisRepack.symm (actualGraphVerticalRead u y)))
    (hN : (G (actualAxisRepack.symm (actualGraphVerticalRead u y))).det<0)
    (hI : MetricJetAt (fun x=>(G x)⁻¹) (actualAxisRepack.symm (actualGraphVerticalRead u y)))
    (hp : ∀ i,DifferentiableAt ℝ (fun x=>p x i) (actualAxisRepack.symm (actualGraphVerticalRead u y)))
    (hP : 0<stationaryGraphPressure G p (actualAxisRepack.symm (actualGraphVerticalRead u y))) :
    let Q := actualGraphVerticalPhysicalFlux G p
    let x := actualAxisRepack.symm (actualGraphVerticalRead u y)
    chartVectorDivergence G (stationaryGraphNormalCoord G p) x=0 ↔
      (∑ i : Ix3,chartDirectional (endUnitAxis i) (Q i.succ∘actualGraphVerticalRead u) y)=
        actualGraphVerticalSource Q u y := by
  intro Q x
  let z := actualGraphVerticalRead u y
  let q := fun i t=>chartVolumeDensity G t*stationaryGraphNormalCoord G p t i
  have h : ∀ i,DifferentiableAt ℝ (q i) x := fun i=>
    (chartVolume_differentiable G x hG hN).mul (stationaryGraphNormalCoord_differentiable G p x hI hp hP i)
  have D (i : Ix4) : DifferentiableAt ℝ (Q i) z := by
    change DifferentiableAt ℝ (q i∘actualAxisRepack.symm) z
    exact (h i).comp z actualAxisRepack.symm.differentiableAt
  have slot (i : Ix4) :
      (fderiv ℝ (Q i) z) (actualAxisRepack (eAxis i))=chartPartial (q i) x i := by
    change (fderiv ℝ (q i∘actualAxisRepack.symm) z) (actualAxisRepack (eAxis i))=_
    rw [((h i).hasFDerivAt.comp z actualAxisRepack.symm.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
    change (fderiv ℝ (q i) x) (actualAxisRepack.symm (actualAxisRepack (eAxis i)))=_
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have eq : actualGraphVerticalDiv Q z=chartWeightedDivergence (chartVolumeDensity G)
       (stationaryGraphNormalCoord G p) x := by
    have t := slot 0
    rw [actual_axisRepack_axis0] at t
    unfold actualGraphVerticalDiv
    change _=∑ i : Ix4,chartPartial (q i) x i
    rw [show (∑ i : Ix4,chartPartial (q i) x i)=
      chartPartial (q 0) x 0+(∑ i : Ix3,chartPartial (q i.succ) x i.succ) from Fin.sum_univ_succ _,t]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have w := slot i.succ
    rwa [actualGraph_axisRepack_all_horizontal_axes] at w
  have W := chartVolume_weighted_actual G (stationaryGraphNormalCoord G p) x hG hS hN
    (stationaryGraphNormalCoord_differentiable G p x hI hp hP)
  have rho : chartVolumeDensity G x≠0 := by
    unfold chartVolumeDensity
    exact Real.sqrt_ne_zero'.mpr (abs_pos.mpr hN.ne)
  rw [←actualGraph_same_maximal_vertical_roots_solve_only_the_true_inhomogeneous_equation Q u y hu D,
    eq,W,mul_eq_zero]
  exact ⟨Or.inr,fun h=>h.resolve_left rho⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_axisRepack_all_horizontal_axes
#print axioms EMClassification.Tod4.actualGraph_vertical_native_spacetime_div_is_same_written_inhomogeneous_graph