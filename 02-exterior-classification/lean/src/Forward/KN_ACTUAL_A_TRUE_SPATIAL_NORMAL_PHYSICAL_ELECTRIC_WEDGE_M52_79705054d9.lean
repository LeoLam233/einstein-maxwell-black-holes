import integration_tod3.RecoveryActualRotatingBochnerInOriginalChart
import integration_tod3.RecoveryActualStaticSameFieldHessianZero
import integration_tod3.StationaryActualOrientedEquationsPull
import integration_tod3.RestActualTrueHarmonicSlice

/-! Lift the actual nonlinear quadratic h-normal chart with unchanged
physical time. The four-dimensional metric and the *same* electric field
transform by this lift. No independent Lorentz chart is needed. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRicci ChartCovariance PairedGeometry
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
local notation "E" => SpaceTimeModel

def knActualPhysicalStaticLift (f:SpaceModel→SpaceModel) (v:E):E:=
  restTimeWrittenSlice (v 0) (f (actualRecoveryProductSpace v))

def knActualPhysicalStaticLiftMatrix (M:SpinRealMatrix):Matrix Ix4 Ix4 ℝ:=
  actualRecoveryStaticBlock (-1) M

theorem kn_actual_the_true_spatial_chart_lift_fixes_the_time_and_its_jacobian_carries_exactly_the_same_spatial_chart_matrix
    (f:SpaceModel→SpaceModel) (z:E) (df:DifferentiableAt ℝ f (actualRecoveryProductSpace z)):
    let L:=knActualPhysicalStaticLift f
    let J:=SpatialChartCovariance.actualChartJacobian f (actualRecoveryProductSpace z)
    L z 0=z 0 ∧ actualRecoveryProductSpace (L z)=f (actualRecoveryProductSpace z) ∧
      ChartCovariance.actualChartJacobian L z=knActualPhysicalStaticLiftMatrix J ∧
      (ChartCovariance.actualChartJacobian L z).det=J.det:=by
  intro L J
  have time:∀v:E,L v 0=v 0:=fun v=>(rest_time_written_slice_reads (v 0) (f (actualRecoveryProductSpace v)) 0).1
  have sp (i:Ix3) (v:E):L v i.succ=f (actualRecoveryProductSpace v) i:=(rest_time_written_slice_reads _ _ i).2
  have s:actualRecoveryProductSpace (L z)=f (actualRecoveryProductSpace z):=by apply PiLp.ext;intro i;exact sp i z
  have ht (j:Ix4):chartPartial (fun v=>L v 0) z j=(eAxis j) 0:=by
    simp_rw [time]
    change fderiv ℝ (axisRead (0:Ix4)) z (eAxis j)=_
    rw [(axisRead (0:Ix4)).fderiv]
    rfl
  have hs (i j:Ix3):chartPartial (fun v=>L v i.succ) z 0=0 ∧
      chartPartial (fun v=>L v i.succ) z j.succ=J i j:=by
    have d:DifferentiableAt ℝ (fun y:SpaceModel=>f y i) (actualRecoveryProductSpace z):=
      (SpatialChartCovariance.axisRead i).differentiableAt.comp _ df
    simp_rw [sp]
    exact actual_recovery_product_scalar_written_partial (fun y:SpaceModel=>f y i) z d j
  have eq:ChartCovariance.actualChartJacobian L z=knActualPhysicalStaticLiftMatrix J:=by
    ext i j
    refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j
    · simpa [eAxis,knActualPhysicalStaticLiftMatrix,actualRecoveryStaticBlock,ChartCovariance.actualChartJacobian] using ht 0
    · simpa [eAxis,knActualPhysicalStaticLiftMatrix,actualRecoveryStaticBlock,ChartCovariance.actualChartJacobian,Ne.symm (Fin.succ_ne_zero b)] using ht b.succ
    · exact (hs a 0).1
    · exact (hs a b).2
  refine ⟨time z,s,eq,?_⟩
  rw [eq]
  let A:=knActualPhysicalStaticLiftMatrix J
  have off (i:Ix3):A 0 i.succ=0:=rfl
  have sub:A.submatrix Fin.succ Fin.succ=J:=rfl
  change A.det=J.det
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp [off,sub,show A 0 0=1 by change -(-1:ℝ)=1;ring]

theorem kn_actual_the_whole_static_metric_and_electric_field_pull_by_the_same_true_block_jacobian
    (J h:SpinRealMatrix) (n:ℝ) (e:Tangent):
    let A:=knActualPhysicalStaticLiftMatrix J
    A.transpose*actualRecoveryStaticBlock (n^2) h*A=actualRecoveryStaticBlock (n^2) (J.transpose*h*J) ∧
      A.transpose*actualRecoveryStaticElectricSlots (-n) e*A=actualRecoveryStaticElectricSlots (-n) (J.transpose *ᵥ e):=by
  intro A
  constructor <;> ext i j <;> refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j <;>
    simp [A,knActualPhysicalStaticLiftMatrix,actualRecoveryStaticBlock,actualRecoveryStaticElectricSlots,
      Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_spatial_chart_lift_fixes_the_time_and_its_jacobian_carries_exactly_the_same_spatial_chart_matrix
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_whole_static_metric_and_electric_field_pull_by_the_same_true_block_jacobian
