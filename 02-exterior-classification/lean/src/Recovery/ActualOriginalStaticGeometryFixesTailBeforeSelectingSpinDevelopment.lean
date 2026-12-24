import integration_tod3.RecoveryActualBeforeAnyModelStaticInverseDeterminesADMDevelopingGram
import integration_tod3.RecoveryActualUnmarkedOuterDevelopmentFromSameGram

/-! Express the static inverse in the *original physical h tensor*.
The lapse, spatial metric and clock can be chosen before choosing
any locally improved spin limit or picking its flat development.
Their exact Schur identity then applies to every such development. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter StationaryRicci ChartCovariance SpinClifford PairedGeometry Tod4 RestHarmonic StationaryRotation
open scoped Topology BigOperators Matrix ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

def actualRecoveryStaticGeometryOldMetricAt (g:Cov2) (z:SpaceTimeModel) (h:SpinRealMatrix) (N:ℝ) : Prop :=
  0<N ∧ ∃dt:SpaceTimeModel→ₗ[ℝ]ℝ,dt (eAxis 0)=1 ∧ ∀v w:SpaceTimeModel,
    let B := rankOneInv (eAxis 0) ((1-mpScale N) • dt)
    chartB g z v w=(mpScale N)⁻¹*(-N^2*dt (B v)*dt (B w)+
      endMatrixPair h (restActualGraphProjection (B v)) (restActualGraphProjection (B w)))

theorem actual_recovery_same_native_development_pairs_arbitrary_vectors
    (Y:SpaceModel→SpaceModel) (y:SpaceModel) (h:SpinRealMatrix)
    (gram:(actualNativeSpatialJacobian Y y).transpose*actualNativeSpatialJacobian Y y=h) (v w:SpaceModel) :
    ∑i:Ix3,(fderiv ℝ Y y v) i*(fderiv ℝ Y y w) i=endMatrixPair h v w := by
  let J:=actualNativeSpatialJacobian Y y
  have eq (u:SpaceModel) : actualNativeCoframeVector J u=fderiv ℝ Y y u := by
    apply PiLp.ext
    intro i
    have H:=actual_spatial_transfer_vector (actualNativeCoframeVector J) u
    rw [actual_native_coframe_vector_writes_matrix] at H
    exact congrFun (H.symm.trans (actual_spatial_transfer_vector (fderiv ℝ Y y) u)) i
  have Q:=actual_native_developing_coframe_local_isometry J h gram v w
  rw [eq,eq] at Q
  have U (p q:SpaceModel) : endMatrixPair (1:SpinRealMatrix) p q=∑i:Ix3,p i*q i := by
    unfold endMatrixPair
    apply Finset.sum_congr rfl
    intro i _
    simp [Matrix.one_apply]
  rwa [U] at Q

theorem actual_recovery_original_static_metric_applies_to_every_physical_coframe_development
    (g:Cov2) (z:SpaceTimeModel) (h:SpinRealMatrix) (N:ℝ)
    (original:actualRecoveryStaticGeometryOldMetricAt g z h N)
    (Y:SpaceModel→SpaceModel) (y:SpaceModel)
    (gram:(actualNativeSpatialJacobian Y y).transpose*actualNativeSpatialJacobian Y y=N^2 • h) :
    actualRecoveryPremodelStaticInverseAt g z Y y := by
  obtain ⟨np,dt,dt0,old⟩:=original
  refine ⟨N,np,dt,dt0,?_⟩
  let B:=rankOneInv (eAxis 0) ((1-mpScale N) • dt)
  have p (v w:SpaceTimeModel) :
      (∑i:Ix3,actualRecoveryPremodelSpatialDifferential Y y i v*actualRecoveryPremodelSpatialDifferential Y y i w)=
        N^2*endMatrixPair h (restActualGraphProjection v) (restActualGraphProjection w) := by
    calc
      _=endMatrixPair (N^2 • h) (restActualGraphProjection v) (restActualGraphProjection w) :=
        actual_recovery_same_native_development_pairs_arbitrary_vectors Y y _ gram _ _
      _=_ := by unfold endMatrixPair; simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  intro v w
  change chartB g z v w=(mpScale N)⁻¹*(-N^2*dt (B v)*dt (B w)+(N⁻¹)^2*
    (∑i:Ix3,actualRecoveryPremodelSpatialDifferential Y y i (B v)*actualRecoveryPremodelSpatialDifferential Y y i (B w)))
  rw [p,←mul_assoc,←mul_pow,inv_mul_cancel₀ np.ne',one_pow,one_mul]
  exact old v w

#print axioms actual_recovery_same_native_development_pairs_arbitrary_vectors
#print axioms actual_recovery_original_static_metric_applies_to_every_physical_coframe_development
end
end EMClassification.Tod3.Recovery