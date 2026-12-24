import TOD2_REALIZATION_MP_ACTUAL_NATIVE_CUT_SMOOTH_EUCLIDEAN_GRAPH_R3
import TOD2_REALIZATION_MP_TRUE_NATIVE_CHRISTOFFEL_R13

/-! Exact physical AF h and K readout on the same Cartesian
flat-time cut in the genuine open MP exterior. -/
namespace EMClassification.MPCenters
open Set Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1280000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_native_flat_time_cut_embedding_velocity
    (x:SpaceModel) (i:Ix3) :
    embeddingVelocity (mpActualEuclideanAssembleSpatialCL:SpaceModel→E) x i=eAxis i.succ := by
  unfold embeddingVelocity
  rw [mpActualEuclideanAssembleSpatialCL.fderiv]
  change (∑j:Ix3,(if i=j then (1:ℝ) else 0) • eAxis j.succ)=eAxis i.succ
  simp only [ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem mp_actual_native_flat_time_cut_spatial_metric_and_second_form
    (P:MPCenters k) (x:SpaceModel) (X:∀j,WithLp.ofLp x≠P.center j) (i j:Ix3) :
    let f:SpaceModel→E:=mpActualEuclideanAssembleSpatialCL
    let _z:=f x
    let H:=P.actualMPAmbientH (WithLp.ofLp x)
    inducedCoord P.actualMPFullNativeMetric f x i j=(if i=j then H^2 else 0)∧
    secondCoord P.actualMPFullNativeMetric f (fun _=>H • eAxis 0) x i j=0 := by
  intro f z H
  let y:P.Exterior:=⟨WithLp.ofLp x,X⟩
  have Z : normMPNativeSpatialProjection z=y.val:=
    (congrArg normMPNativeSpatialProjection (mp_actual_Euclidean_assemble_same_spatial_rows x)).trans
      (actual_mp_assemble_cartesian_reads_both_true_coordinates (0,WithLp.ofLp x)).2
  have HZ : P.actualMPFullNativeH z=H:=congrArg P.actualMPAmbientH Z
  have B (y:SpaceModel) (i:Ix3):embeddingVelocity f y i=eAxis i.succ:=
    mp_actual_native_flat_time_cut_embedding_velocity y i
  have hg : P.actualMPFullNativeMetric z=mpStaticNativeMetric H:=congrArg mpStaticNativeMetric HZ
  constructor
  · unfold inducedCoord
    rw [B x i,B x j]
    change (∑a:Ix4,∑b:Ix4,P.actualMPFullNativeMetric z a b*(eAxis i.succ) a*(eAxis j.succ) b)=_
    rw [hg]
    simp [eAxis,mpStaticNativeMetric]
    by_cases A:i=j
    · subst j
      simp [Matrix.diagonal_apply_eq]
    · have B₀ : i.succ≠j.succ:=fun H=>A (Fin.succ_inj.mp H)
      rw [Matrix.diagonal_apply_ne _ B₀,ite_eq_right A]
  · have d (a:Ix4):(fderiv ℝ (fun X=>embeddingVelocity f X j a) x
        (WithLp.toLp 2 (fun k=>if i=k then (1:ℝ) else 0)))=0 := by
      have R : (fun X=>embeddingVelocity f X j a)=(fun _:SpaceModel=>(eAxis j.succ) a):=
        funext (fun X=>congrArg (fun v:E=>v a) (B X j))
      rw [R,(hasFDerivAt_const (𝕜:=ℝ) ((eAxis j.succ) a) x).fderiv,zero_apply]
    have Γ : christoffel P.actualMPFullNativeMetric z 0 i.succ j.succ=0 := by
      rw [P.actualMP_true_native_Christoffel_slot z y Z]
      simp [mpStaticFullGamma]
    have G (a:Ix4) : embeddingAcceleration P.actualMPFullNativeMetric f x i j a=
        christoffel P.actualMPFullNativeMetric z a i.succ j.succ := by
      unfold embeddingAcceleration
      rw [d a,B x i,B x j]
      change 0+∑p:Ix4,∑q:Ix4,christoffel P.actualMPFullNativeMetric z a p q*(eAxis i.succ) p*(eAxis j.succ) q=_
      simp [eAxis]
    unfold secondCoord
    change -(∑a:Ix4,∑b:Ix4,P.actualMPFullNativeMetric z a b*(H • eAxis 0: E) a*
      embeddingAcceleration P.actualMPFullNativeMetric f x i j b)=0
    simp only [hg,G]
    simp [eAxis,mpStaticNativeMetric]
    apply Finset.sum_eq_zero
    intro a _
    by_cases A:(0:Ix4)=a
    · subst a
      rw [Γ,mul_zero]
    · rw [Matrix.diagonal_apply_ne _ A,zero_mul,zero_mul]

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_native_flat_time_cut_embedding_velocity
#print axioms EMClassification.MPCenters.mp_actual_native_flat_time_cut_spatial_metric_and_second_form
