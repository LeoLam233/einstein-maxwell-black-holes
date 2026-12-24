import TOD4_GRAPH_ACTUAL_VERTICAL_SPACETIME_DIV_READ_R2
import TOD4_GRAPH_APPENDIX_FULL_JET_SECANT_R3

/-! The exact time-source regraph equation is in the same C30R
Appendix jet carrier (x,u,Du). Its time derivatives hold x and
Du fixed, so this source never consumes an extra graph derivative. -/
namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section

def actualGraphVerticalPhysicalSlope (u : SpaceModel→ℝ) : GraphSlopeField :=
  fun z i=>(horizonWrittenDualVector (fderiv ℝ u (actualAxisRepack z).2)) i

def actualGraphVerticalFrozenJetFlux (G : Cov2) (i : Ix4) (j : ActualGraphFullJet) : ℝ :=
  actualGraphVerticalPhysicalFlux G (fun _ k=>j.2.2 k) i (j.2.1,j.1)

def actualGraphVerticalFrozenJetTimeSource (G : Cov2) (i : Ix4) (j : ActualGraphFullJet) : ℝ :=
  (fderiv ℝ (fun t : ℝ=>actualGraphVerticalFrozenJetFlux G i (j.1,t,j.2.2)) j.2.1) 1

def actualGraphVerticalOriginalLowerSource (G : Cov2) (j : ActualGraphFullJet) : ℝ :=
  (∑ i : Ix3,actualGraphVerticalFrozenJetTimeSource G i.succ j*j.2.2 i)-
    actualGraphVerticalFrozenJetTimeSource G 0 j

theorem actualGraph_frozen_jet_flux_same_true_regraph_slope
    (G : Cov2) (u : SpaceModel→ℝ) (i : Ix4) (x : SpaceModel) (t : ℝ) :
    actualGraphVerticalPhysicalFlux G (actualGraphVerticalPhysicalSlope u) i (t,x)=
      actualGraphVerticalFrozenJetFlux G i (x,t,(actualGraphFullJetDisplay u x).2.2) := by
  have a : actualGraphVerticalPhysicalSlope u (actualAxisRepack.symm (t,x))=
      fun k=>(actualGraphFullJetDisplay u x).2.2 k := by
    unfold actualGraphVerticalPhysicalSlope actualGraphFullJetDisplay
    rw [ContinuousLinearEquiv.apply_symm_apply]
  simp only [actualGraphVerticalFrozenJetFlux,actualGraphVerticalPhysicalFlux,
    stationaryGraphNormalCoord,stationaryGraphPressure,a]

theorem actualGraph_same_regraph_actual_slope_in_Appendix_axis
    (u : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3) :
    (actualGraphFullJetDisplay u x).2.2 i=(fderiv ℝ u x) (endUnitAxis i) := by
  unfold actualGraphFullJetDisplay horizonWrittenDualVector
  rw [endUnitAxis_basis]

theorem actualGraph_regraph_original_time_source_from_same_full_jet
    (G : Cov2) (u : SpaceModel→ℝ) (x : SpaceModel)
    (D : ∀ i,DifferentiableAt ℝ (actualGraphVerticalPhysicalFlux G (actualGraphVerticalPhysicalSlope u) i) (u x,x)) :
    actualGraphVerticalSource (actualGraphVerticalPhysicalFlux G (actualGraphVerticalPhysicalSlope u)) u x=
      actualGraphVerticalOriginalLowerSource G (actualGraphFullJetDisplay u x) := by
  let Q := actualGraphVerticalPhysicalFlux G (actualGraphVerticalPhysicalSlope u)
  let p := (actualGraphFullJetDisplay u x).2.2
  have read (i : Ix4) :
      (fderiv ℝ (Q i) (u x,x)) (1,0)=
        actualGraphVerticalFrozenJetTimeSource G i (actualGraphFullJetDisplay u x) := by
    have E : (fun t : ℝ=>Q i (t,x))=(fun t=>actualGraphVerticalFrozenJetFlux G i (x,t,p)) :=
      funext (actualGraph_frozen_jet_flux_same_true_regraph_slope G u i x)
    have J : HasDerivAt (fun t : ℝ=>(t,x)) (1,0) (u x) :=
      (hasDerivAt_id (u x)).prodMk (hasDerivAt_const (u x) x)
    have H := (D i).hasFDerivAt.comp_hasDerivAt (u x) J
    change HasDerivAt (fun t=>Q i (t,x)) ((fderiv ℝ (Q i) (u x,x)) (1,0)) (u x) at H
    rw [E] at H
    have e := congrArg (fun L : ℝ→L[ℝ]ℝ=>L 1) H.hasFDerivAt.fderiv
    change _=(fderiv ℝ (fun t=>actualGraphVerticalFrozenJetFlux G i (x,t,p)) (u x)) 1
    simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul] using e.symm
  unfold actualGraphVerticalSource actualGraphVerticalOriginalLowerSource actualGraphVerticalRead
  change (∑ i : Ix3,(fderiv ℝ (Q i.succ) (u x,x)) (1,0)*(fderiv ℝ u x) (endUnitAxis i))-
    (fderiv ℝ (Q 0) (u x,x)) (1,0)=_
  simp_rw [read,actualGraph_same_regraph_actual_slope_in_Appendix_axis]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_frozen_jet_flux_same_true_regraph_slope
#print axioms EMClassification.Tod4.actualGraph_regraph_original_time_source_from_same_full_jet