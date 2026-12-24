import integration_tod3.RecoveryActualSameOriginalADMOrbitMetricNormalizesDevelopment
import integration_tod3.RecoveryActualMPInverseFullJets
import integration_tod3.RestActualOriginalGraphTimeShear

/-! The outer developing normalization is available BEFORE topology
identifies even one puncture and before any Coulomb representation:
the pre-model static rank-one inverse and the same developed N²h
give exactly the original harmonic optical Gram, in an arbitrary clock. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function StationaryRicci ChartCovariance Tod4 RestHarmonic SpinClifford StationaryRotation
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

def actualRecoveryPremodelSpatialDifferential (Y:SpaceModel→SpaceModel) (y:SpaceModel) (i:Ix3) :
    SpaceTimeModel→L[ℝ]ℝ :=
  (PiLp.proj 2 (fun _:Ix3=>ℝ) i).comp ((fderiv ℝ Y y).comp restActualGraphProjection)

def actualRecoveryPremodelStaticInverseAt (g:Cov2) (z:SpaceTimeModel) (Y:SpaceModel→SpaceModel) (y:SpaceModel) : Prop :=
  ∃N:ℝ,0<N ∧ ∃dt:SpaceTimeModel→ₗ[ℝ]ℝ,dt (eAxis 0)=1 ∧
    ∀v w:SpaceTimeModel,
      let B:=rankOneInv (eAxis 0) ((1-mpScale N) • dt)
      chartB g z v w=(mpScale N)⁻¹*(-N^2*dt (B v)*dt (B w)+
        (N⁻¹)^2*(∑i:Ix3,actualRecoveryPremodelSpatialDifferential Y y i (B v)*actualRecoveryPremodelSpatialDifferential Y y i (B w)))

theorem actual_recovery_premodel_static_inverse_gives_unscaled_optical_Gram
    (g:Cov2) (z:SpaceTimeModel) (Y:SpaceModel→SpaceModel) (y:SpaceModel)
    (static:actualRecoveryPremodelStaticInverseAt g z Y y) :
    (actualNativeSpatialJacobian Y y).transpose*actualNativeSpatialJacobian Y y=restActualPhysicalOrbitMetric g z := by
  obtain ⟨N,np,dt,dt0,old⟩ := static
  let p := actualRecoveryPremodelSpatialDifferential Y y
  let dy := fun i:Ix3=>(p i).toLinearMap
  let B := 1+N⁻¹
  have B₀ : 0<B := add_pos zero_lt_one (inv_pos.mpr np)
  have p0 (i:Ix3) : dy i (eAxis 0)=0 := by
    change ((fderiv ℝ Y y) (restActualGraphProjection (eAxis 0))) i=0
    rw [rest_actual_graph_projection_axis0,map_zero]
    rfl
  have ps (i j:Ix3) : dy i (eAxis j.succ)=actualNativeSpatialJacobian Y y i j := by
    change ((fderiv ℝ Y y) (restActualGraphProjection (eAxis j.succ))) i=_
    rw [rest_actual_graph_projection_axes,actualNativeSpatialJacobian,actual_spatial_transfer_axis]
  have inv := actual_MP_original_metric_full_static_inverse (eAxis 0) dt dy dt0 p0 N np (fun v w=>chartB g z v w) old
  have comp (i j:Ix4) : g z i j= -(B⁻¹)^2*dt (eAxis i)*dt (eAxis j)+B^2*(∑a:Ix3,dy a (eAxis i)*dy a (eAxis j)) :=
    (chartB_axes g z i j).symm.trans (inv _ _)
  ext i j
  change ((actualNativeSpatialJacobian Y y).transpose*actualNativeSpatialJacobian Y y) i j=
    -(g z 0 0)*g z i.succ j.succ+g z 0 i.succ*g z 0 j.succ
  rw [comp 0 0,comp i.succ j.succ,comp 0 i.succ,comp 0 j.succ]
  simp only [dt0,p0,ps,zero_mul,Finset.sum_const_zero,mul_zero,add_zero,mul_one,Matrix.mul_apply,Matrix.transpose_apply]
  field_simp [B₀.ne']
  ring

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_selected_ADM_normalizes_development_before_any_model_or_poles
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (Y : SpaceModel→SpaceModel) (R:ℝ) (Ys:ContDiffOn ℝ 2 Y {y|R<‖y‖})
    (static:∀ y,R<‖y‖→actualRecoveryPremodelStaticInverseAt D.A.toPhysicalChart.metric (restTimeWrittenSlice τ y) Y y) :
    ∃ (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (S B L:ℝ),0≤B ∧ 0≤L ∧
      ∀x,S≤‖x‖→0<(actualNativeSpatialJacobian (fun y=>A.symm (Y y)) x).det ∧
        ‖fderiv ℝ (fun y=>A.symm (Y y)) x-ContinuousLinearMap.id ℝ SpaceModel‖≤B*‖x‖^(-(3/2):ℝ) ∧
        ‖A.symm (Y x)-x‖≤L :=
  actual_recovery_original_ADM_orbit_Gram_normalizes_same_development H τ D Y R Ys
    (fun y hy=>actual_recovery_premodel_static_inverse_gives_unscaled_optical_Gram _ _ Y y (static y hy))

#print axioms actual_recovery_premodel_static_inverse_gives_unscaled_optical_Gram
#print axioms actual_recovery_selected_ADM_normalizes_development_before_any_model_or_poles
end
end EMClassification.Tod3.Recovery