import TOD2_FORWARD_KN_ACTUAL_ONE_GLOBAL_CENTER_AND_RADIUS_FOR_THE_ROUND_ORBIT_FROM_THE_SAME_PARALLEL_ELECTRIC_GRADIENT_M30
import integration_tod3.RecoveryActualSameManifoldDevelopsFromLocalImprovedSpin
import integration_tod3.SpinActualNativeImprovedConformal
import integration_tod3.RecoveryActualRoundCompactStrips

/-! Round branch analog of the static prematching coordinate construction:
the local genuine improved spinors and the original unit parallel electric
gradient produce one Y, one actual origin, and the correct globally
scaled cone radius, including d₀=0. No center, radius equation or
development was added to the inputs. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000

theorem kn_actual_same_original_improved_spin_and_true_parallel_E_produce_a_single_developing_cone_with_same_metric_jets
    {B:Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B] [SimplyConnectedSpace B]
    (A:ActualSpatialMetricAtlas B) (u:B→ℝ) (b:B)
    (us:∀q,ContDiffOn ℝ ∞ (u∘(A.chart q).symm) (A.chart q).target)
    (tr:∀i j x,x∈(A.chart i).source∩(A.chart j).source→ContDiffAt ℝ ∞ (A.transition i j) (A.chart i x))
    (sy:∀q z,z∈(A.chart q).target→∀i j,A.metric q z i j=A.metric q z j i)
    (hp:∀q z,z∈(A.chart q).target→∀w:Tangent,w≠0→0<spinPhysicalQuadratic (A.metric q z) w)
    (improved:∀x,Nonempty (ActualLocalImprovedLimitAtPoint A u x))
    (unit:∀q z,z∈(A.chart q).target→∑j:Ix3,normCutSpatialPartial (u∘(A.chart q).symm) z j*
      actualRecoveryGradient (A.metric q) (u∘(A.chart q).symm) z j=1)
    (par:∀q z,z∈(A.chart q).target→∀i k,actualRecoveryWrittenCovariant (A.metric q)
      (actualRecoveryGradient (A.metric q) (u∘(A.chart q).symm)) z i k=0):
    ∃(Y:B→SpaceModel) (c:SpaceModel),IsLocalHomeomorph Y ∧
      (∀q z,z∈(A.chart q).target→ContDiffAt ℝ ∞ (Y∘(A.chart q).symm) z ∧
        (actualNativeSpatialJacobian (Y∘(A.chart q).symm) z).transpose*actualNativeSpatialJacobian (Y∘(A.chart q).symm) z=
          (Real.exp (u ((A.chart q).symm z)))^2 • A.metric q z) ∧
      (∀x,dist (Y x) c=Real.exp (u x)) ∧
      ∀(d:ℝ) (p N:B→ℝ),(∀x,0<p x+N x)→(∀x,u x=Real.log (p x+N x))→
        ∀x,dist ((actualRoundLapseScale d)⁻¹ • Y x) ((actualRoundLapseScale d)⁻¹ • c)=actualRoundLapseRadius d (p x) (N x) := by
  obtain ⟨Y,yl,dev⟩:=actual_recovery_one_original_development_from_local_improved_limits A u us tr sy hp improved b
  let l:=fun x=>Real.exp (u x)
  have du (q:B) (z:SpaceModel) (hz:z∈(A.chart q).target):DifferentiableAt ℝ (u∘(A.chart q).symm) z:=
    ((us q).contDiffAt ((A.chart q).open_target.mem_nhds hz)).differentiableAt (by simp)
  have logE (q:B) (z:SpaceModel) (hz:z∈(A.chart q).target):
      nativeSpinConformalLogDifferential (l∘(A.chart q).symm) z=fun j=>normCutSpatialPartial (u∘(A.chart q).symm) z j:=
    actual_native_exp_log_differential _ _ (du q z hz)
  have w (q:B) (z:SpaceModel) (hz:z∈(A.chart q).target):
      actualRecoveryLogVector (A.metric q) (l∘(A.chart q).symm) z=actualRecoveryGradient (A.metric q) (u∘(A.chart q).symm) z:=by
    unfold actualRecoveryLogVector
    rw [logE q z hz]
    rfl
  have wd (q:B) (z:SpaceModel) (hz:z∈(A.chart q).target) (i k:Ix3):
      actualRecoveryWrittenCovariant (A.metric q) (actualRecoveryLogVector (A.metric q) (l∘(A.chart q).symm)) z i k=0:=by
    have eq:(fun y=>actualRecoveryLogVector (A.metric q) (l∘(A.chart q).symm) y k)=ᶠ[𝓝 z]
        (fun y=>actualRecoveryGradient (A.metric q) (u∘(A.chart q).symm) y k):=
      ((A.chart q).open_target.eventually_mem hz).mono (fun y hy=>congrFun (w q y hy) k)
    have h:=par q z hz i k
    unfold actualRecoveryWrittenCovariant normCutSpatialPartial at h ⊢
    rw [eq.fderiv_eq,w q z hz]
    exact h
  obtain ⟨c,_,rad⟩:=kn_actual_one_global_center_and_polar_radius_follow_from_the_actual_parallel_unit_gradient A l Y b
    (fun x=>Real.exp_pos (u x)) (fun q=>(us q).exp.of_le (by norm_num))
    (fun q z hz=>((dev q z hz).1.of_le (by norm_num)).contDiffWithinAt) sy hp
    (fun q z hz=>by rw [logE q z hz,w q z hz];exact unit q z hz) wd (fun q z hz=>(dev q z hz).2)
  refine ⟨Y,c,yl,dev,rad,?_⟩
  intro d p N pn same x
  let k:=actualRoundLapseScale d
  have kp:0<k:=actual_round_lapse_scale_positive d
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr kp).le,←dist_eq_norm,rad x]
  change k⁻¹*Real.exp (u x)=(p x+N x)/k
  rw [same x,Real.exp_log (pn x),div_eq_mul_inv,mul_comm]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_same_original_improved_spin_and_true_parallel_E_produce_a_single_developing_cone_with_same_metric_jets
