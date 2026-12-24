import integration_tod3.RecoveryActualForwardOriginalStaticSliceContractionsSupplyTheEntirePremodelPair
import integration_tod3.RestActualOriginalNativeProductHarmonicMetric

/-! Covariant reduction of the ADM inverse. Its time leg is the
original physical clock pulled to the original harmonically marked
tube. All three spatial legs use the actual metric-transition identity,
not a second static geometry on that tube. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic SpinClifford StationaryRotation ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

theorem actual_recovery_arbitrary_vectors_in_a_native_spatial_metric_pull
    (g:SpatialCov2) (f:SpaceModel→SpaceModel) (x v w:SpaceModel) :
    endMatrixPair (actualNativeSpatialMetricPull g f x) v w=
      endMatrixPair (g (f x)) (fderiv ℝ f x v) (fderiv ℝ f x w) := by
  let J:=actualSpatialTransferMatrix (fderiv ℝ f x)
  let G:=g (f x)
  let V:=fun i:Ix3=>v i
  let W:=fun i:Ix3=>w i
  have a:J.mulVec V=fun i=>fderiv ℝ f x v i:=actual_spatial_transfer_vector _ _
  have b:J.mulVec W=fun i=>fderiv ℝ f x w i:=actual_spatial_transfer_vector _ _
  have dot (m:SpinRealMatrix) (v w:SpaceModel) : endMatrixPair m v w=dotProduct (fun i=>v i) (m.mulVec (fun i=>w i)) := by
    unfold endMatrixPair dotProduct Matrix.mulVec
    simp only [dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [dot,dot]
  change dotProduct V ((J.transpose*G*J).mulVec W)=dotProduct (fun i=>fderiv ℝ f x v i) (G.mulVec (fun i=>fderiv ℝ f x w i))
  rw [←a,←b,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec,dotProduct_comm (G.mulVec (J.mulVec W))]

theorem actual_recovery_original_inverse_transports_to_the_same_written_original_metric
    {V:Type*} [AddCommGroup V] [Module ℝ V]
    (g:V→ₗ[ℝ]V→ₗ[ℝ]ℝ) (T:V) (dt:V→ₗ[ℝ]ℝ) (dx:V→ₗ[ℝ]SpaceModel) (N:ℝ) (pos:0<N)
    (G:Cov2) (z:SpaceTimeModel) (h localh:SpinRealMatrix)
    (L:SpaceTimeModel→ₗ[ℝ]V) (time:L (eAxis 0)=T) (t0:dt T=1)
    (metric:∀v w,chartB G z v w=g (L v) (L w))
    (spatial:∀v w,endMatrixPair localh (dx (L v)) (dx (L w))=
      endMatrixPair h (restActualGraphProjection v) (restActualGraphProjection w))
    (old:∀v w,let B:=rankOneInv T ((1-mpScale N) • dt)
      g v w=(mpScale N)⁻¹*(-N^2*dt (B v)*dt (B w)+endMatrixPair localh (dx (B v)) (dx (B w)))) :
    actualRecoveryStaticGeometryOldMetricAt G z h N := by
  let t:=dt.comp L
  let B:=rankOneInv T ((1-mpScale N) • dt)
  let b:=rankOneInv (eAxis 0) ((1-mpScale N) • t)
  have natural (v:SpaceTimeModel) : L (b v)=B (L v):=by
    dsimp only [b,B,rankOneInv]
    rw [map_sub,map_smul,time];rfl
  refine ⟨pos,t,show dt (L (eAxis 0))=1 from time.symm ▸ t0,?_⟩
  intro v w
  change chartB G z v w=(mpScale N)⁻¹*(-N^2*dt (L (b v))*dt (L (b w))+endMatrixPair h _ _)
  rw [metric,old]
  change (mpScale N)⁻¹*(-N^2*dt (B (L v))*dt (B (L w))+endMatrixPair localh (dx (B (L v))) (dx (B (L w))))=
    (mpScale N)⁻¹*(-N^2*dt (L (b v))*dt (L (b w))+endMatrixPair h (restActualGraphProjection (b v)) (restActualGraphProjection (b w)))
  rw [←natural v,←natural w,spatial]

#print axioms actual_recovery_arbitrary_vectors_in_a_native_spatial_metric_pull
#print axioms actual_recovery_original_inverse_transports_to_the_same_written_original_metric
end
end EMClassification.Tod3.Recovery