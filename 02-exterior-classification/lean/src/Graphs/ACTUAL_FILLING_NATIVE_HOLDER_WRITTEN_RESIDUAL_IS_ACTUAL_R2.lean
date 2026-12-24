import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_LOCAL_SAME_POLYNOMIAL_RESIDUAL
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_REGISTERED_C2_RESIDUAL_R5
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The approximate-space chart residual is neither a second
model equation nor a change of density. Its actual value agrees
pointwise with the physical registered maximal graph residual. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Matrix ContinuousLinearMap
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford EMClassification.Tod3.SwitchedFlux
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B X : Type*} [TopologicalSpace B] [MetricSpace X]

set_option maxHeartbeats 2400000 in
theorem actualFilling_Holder_polynomial_residual_reads_same_chart_divergence
    (α : ℝ) (A : ActualSpatialMetricAtlas B) (U : ActualFillingC2RegisteredGraphData A)
    (q : B) (y : SpaceModel) (Y : y∈(A.chart q).target) (x : X)
    (a : ActualFillingPhysicalJetAtom→actualGraphHolderSubmodule X α)
    (same : ∀ j,(a j).val.1 x=actualFillingWrittenGraphAtom (U.G q) (U.slope q) (U.read q) j y) :
    let P := (actualFillingPhysicalPressurePoly (X:=X) α).eval α a
    let Q := fun i=>(actualFillingPhysicalNumeratorPoly (X:=X) α i).eval α a
    let S := fun _ : actualGraphHolderSubmodule X α=>(ActualFillingHolderPoly.atom (.literal 0) : ActualFillingPhysicalJetPoly X α)
    let DP := fun i=>((actualFillingPhysicalPressurePoly (X:=X) α).chartDerive α
      (actualFillingPhysicalJetDiff α i) S).eval α a
    let DQ := fun i=>((actualFillingPhysicalNumeratorPoly (X:=X) α i).chartDerive α
      (actualFillingPhysicalJetDiff α i) S).eval α a
    let v := (Real.sqrt (P.val.1 x))⁻¹
    U.residual ((A.chart q).symm y)=
      (∑ i : Ix3,((DQ i).val.1 x*v+(Q i).val.1 x*((-(1/2:ℝ))*v^3)*(DP i).val.1 x))/
        actualHorizontalChartDensity (A.metric q) y := by
  intro P Q S DP DQ v
  let b := actualFillingWrittenGraphAtom (U.G q) (U.slope q) (U.read q)
  let C := fun (c : actualGraphHolderSubmodule X α) (_ : SpaceModel)=>c.val.1 x
  let O := (A.chart q).target
  have T := (A.chart q).open_target.mem_nhds Y
  let g := fun w=>U.G q (U.read q w)
  have dI (i j : Ix4) : DifferentiableAt ℝ (fun z=>(g z)⁻¹ i j) y :=
    ((actualMatrix_inverse_coefficient_contDiffOn O g (U.metricSmooth q)
      (fun z Z=>(U.negative q z Z).ne) i j).contDiffAt T).differentiableAt (by simp)
  have dr : DifferentiableAt ℝ (fun z=>Real.sqrt (-(g z).det)) y :=
    ((((actualMatrix_det_contDiffOn O g (U.metricSmooth q)).neg).sqrt
      (fun z Z=>(neg_pos.mpr (U.negative q z Z)).ne')).contDiffAt T).differentiableAt (by simp)
  have dp (j : Ix3) : DifferentiableAt ℝ (fun z=>U.slope q (U.read q z) j) y :=
    ((U.slopeC1 q j).contDiffAt T).differentiableAt (by simp)
  have D := actualFilling_physical_pressure_and_numerator_differentiable_on_same_chart α
    (U.G q) (U.slope q) (U.read q) y dI dr dp (fun c=>c.val.1 x)
  have row (f : ActualFillingPhysicalJetPoly X α) :
      f.chartRead α b C y=(f.eval α a).val.1 x :=
    f.chartRead_matches_HolderEval α a b C x y (fun j=>(same j).symm) (fun _=>rfl)
  let p := fun z=>stationaryGraphPressure (U.G q) (U.slope q) (U.read q z)
  have pp : p y=P.val.1 x := by
    have E := row (actualFillingPhysicalPressurePoly (X:=X) α)
    rw [actualFillingPhysicalPressurePoly_same_original_value] at E
    exact E
  have qq (i : Ix3) :
      actualFillingNativeGraphNumerator (U.G q) (U.slope q) (U.read q) i y=(Q i).val.1 x := by
    have E := row (actualFillingPhysicalNumeratorPoly (X:=X) α i)
    rw [actualFillingPhysicalNumeratorPoly_same_original_value] at E
    exact E
  have rows (i : Ix3) :
      chartDirectional (endUnitAxis i) p y=(DP i).val.1 x ∧
      chartDirectional (endUnitAxis i)
        (actualFillingNativeGraphNumerator (U.G q) (U.slope q) (U.read q) i) y=(DQ i).val.1 x := by
    have L := actualFillingPhysicalPressureAndNumerator_axis_read_same_C2_height α
      (U.G q) (U.slope q) (U.read q) y i dI dr dp (fun c=>c.val.1 x)
    exact ⟨L.1.trans (row _),L.2.trans (row _)⟩
  have sx := (A.chart q).map_target Y
  rw [U.residual_reads_actual_written q ((A.chart q).symm y) sx,(A.chart q).right_inv Y]
  have L := actualFilling_native_registered_divergence_reads_true_pressure_jets A U.G U.read U.slope
    q y Y (U.negative q) (U.pressure q y Y) D.1 D.2
  rw [L]
  unfold v
  change (∑ i : Ix3,(
    chartDirectional (endUnitAxis i) (actualFillingNativeGraphNumerator (U.G q) (U.slope q) (U.read q) i) y*
      (Real.sqrt (p y))⁻¹+actualFillingNativeGraphNumerator (U.G q) (U.slope q) (U.read q) i y*
        ((-(1/2:ℝ))*((Real.sqrt (p y))⁻¹)^3)*chartDirectional (endUnitAxis i) p y))/_ = _
  rw [pp]
  congr 1
  exact Finset.sum_congr rfl (fun i _=>by rw [qq i,(rows i).1,(rows i).2])

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_Holder_polynomial_residual_reads_same_chart_divergence
