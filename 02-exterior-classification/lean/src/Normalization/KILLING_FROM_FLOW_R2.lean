import GEODESIC_ACTUAL_CONNECTION_DIFFERENTIAL
import STATIONARY_WRITTEN_CHART_CORE_R3
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Infinitesimal stationarity in the actual written spacetime
chart. The flow and its spatial differential are differentiated
together; the Killing equation is not an extra physical premise. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 3100000
local notation "E" => SpaceTimeModel
local notation "Q" => ℝ×SpaceTimeModel

def normWrittenFlowV (F : Q→E) (z : E) : E := fderiv ℝ F ((0:ℝ),z) (1,0)

def normWrittenFlowPush (F : Q→E) (t : ℝ) (z A : E) : E := fderiv ℝ F (t,z) (0,A)

theorem norm_joint_flow_mixed_derivative (F : Q→E) (z A : E)
    (hF : ContDiffAt ℝ (1+1) F (0,z)) :
    HasDerivAt (fun t=>normWrittenFlowPush F t z A) (fderiv ℝ (normWrittenFlowV F) z A) 0 := by
  have H := (hF.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have dT : HasDerivAt (fun t:ℝ=>(t,z)) ((1:ℝ),(0:E)) 0 :=
    (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) z)
  have dY : HasFDerivAt (fun x:E=>((0:ℝ),x)) ((0:E→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ E)) z :=
    (hasFDerivAt_const (0:ℝ) z).prodMk (hasFDerivAt_id z)
  have L := (H.hasFDerivAt.comp_hasDerivAt 0 dT).clm_apply
    (hasDerivAt_const (0:ℝ) ((0:ℝ),A))
  have B := (H.hasFDerivAt.comp z dY).clm_apply (hasFDerivAt_const (((1:ℝ),(0:E)):Q) z)
  have eq : fderiv ℝ (normWrittenFlowV F) z A=
      fderiv ℝ (fderiv ℝ F) (0,z) (0,A) (1,0) := by
    change HasFDerivAt (normWrittenFlowV F) _ z at B
    rw [B.fderiv]
    simp [ContinuousLinearMap.flip_apply]
  rw [eq,←hF.isSymmSndFDerivAt (by simp;decide) ((1:ℝ),(0:E)) ((0:ℝ),A)]
  change HasDerivAt (fun t=>normWrittenFlowPush F t z A) _ 0 at L
  simpa only [map_zero,add_zero] using L

theorem norm_written_flow_initial_push (F : Q→E) (z A : E)
    (hF : DifferentiableAt ℝ F (0,z))
    (identity : (fun y=>F (0,y))=ᶠ[𝓝 z] id) :
    normWrittenFlowPush F 0 z A=A := by
  unfold normWrittenFlowPush
  rw [←jointChartSpatialDifferential_eq_slice F 0 z A hF,identity.fderiv_eq,
    (hasFDerivAt_id z).fderiv]
  rfl

theorem norm_actual_stationary_writes_killing (G : Cov2) (F : Q→E) (z : E)
    (M : MetricConnectionAt G z) (hF : ContDiffAt ℝ (1+1) F (0,z))
    (identity : (fun y=>F (0,y))=ᶠ[𝓝 z] id)
    (isom : ∀ᶠ t in 𝓝 (0:ℝ),∀ A B,chartB G (F (t,z))
      (normWrittenFlowPush F t z A) (normWrittenFlowPush F t z B)=chartB G z A B) (A B : E) :
    let V := normWrittenFlowV F
    chartB G z (fderiv ℝ V z A+chartGamma G z A (V z)) B+
      chartB G z A (fderiv ℝ V z B+chartGamma G z B (V z))=0 := by
  intro V
  have dz : F (0,z)=z := identity.eq_of_nhds
  have dF := hF.differentiableAt (by decide)
  have d₀ : DifferentiableAt ℝ (fun t:ℝ=>F (t,z)) 0 :=
    dF.comp 0 (differentiableAt_id.prodMk (differentiableAt_const z))
  have J : HasDerivAt (fun t:ℝ=>F (t,z)) (V z) 0 := by
    have h := d₀.hasDerivAt
    change HasDerivAt (fun t:ℝ=>F (t,z)) (fderiv ℝ (fun t:ℝ=>F (t,z)) 0 1) 0 at h
    rwa [jointChartTimeDifferential_eq_slice F 0 1 z dF] at h
  have hA : normWrittenFlowPush F 0 z A=A := norm_written_flow_initial_push F z A dF identity
  have hB : normWrittenFlowPush F 0 z B=B := norm_written_flow_initial_push F z B dF identity
  have W := M.pair_deriv J dz (norm_joint_flow_mixed_derivative F z A hF)
    (norm_joint_flow_mixed_derivative F z B hF)
  rw [hA,hB,M.torsion (V z) A,M.torsion (V z) B] at W
  have hEq : (fun t=>chartB G (F (t,z)) (normWrittenFlowPush F t z A) (normWrittenFlowPush F t z B))=ᶠ[𝓝 (0:ℝ)]
      (fun _=>chartB G z A B) := isom.mono (fun _ h=>h A B)
  exact W.unique ((hasDerivAt_const (0:ℝ) (chartB G z A B)).congr_of_eventuallyEq hEq)

end
end EMClassification
#print axioms EMClassification.norm_joint_flow_mixed_derivative
#print axioms EMClassification.norm_actual_stationary_writes_killing
