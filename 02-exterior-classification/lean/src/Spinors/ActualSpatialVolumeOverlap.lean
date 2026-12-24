import integration_tod3.SpinActualNativeFullScalarCurvature
import NULL_AREA_VOLUME_PULLBACK
import NULL_AREA_DENSITY_TRANSPORT_R2
import DOC_ACTUAL_END_METRIC_READ_R3

/-! Geometry of the same spatial volume across real written chart
overlaps. The actual Frechet Jacobian in the actual Euclidean
end axes is used, not a fresh volume measure on each patch. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory
open scoped BigOperators
noncomputable section

def actualSpatialTransferMatrix (L : SpaceModel→L[ℝ]SpaceModel) : SpinRealMatrix :=
  LinearMap.toMatrix (EuclideanSpace.basisFun Ix3 ℝ).toBasis
    (EuclideanSpace.basisFun Ix3 ℝ).toBasis L.toLinearMap

theorem actual_spatial_transfer_axis (L : SpaceModel→L[ℝ]SpaceModel) (a b : Ix3) :
    actualSpatialTransferMatrix L a b=L (endUnitAxis b) a := by
  rw [actualSpatialTransferMatrix,LinearMap.toMatrix_apply]
  simp only [endUnitAxis_basis]
  rfl

theorem actual_spatial_transfer_det (L : SpaceModel→L[ℝ]SpaceModel) :
    (actualSpatialTransferMatrix L).det=L.det :=
  LinearMap.det_toMatrix _ _

theorem actual_spatial_transfer_vector (L : SpaceModel→L[ℝ]SpaceModel) (v : SpaceModel) :
    (actualSpatialTransferMatrix L).mulVec (fun i=>v i)=fun i=>L v i := by
  funext i
  simp only [Matrix.mulVec,dotProduct,actual_spatial_transfer_axis]
  let R := (PiLp.proj 2 (fun _ : Ix3=>ℝ) i).comp L
  have E := congrArg (fun u : SpaceModel=>R u) (sum_smul_endUnitAxis v)
  rw [map_sum] at E
  simp only [map_smul,smul_eq_mul] at E
  change (∑ j : Ix3,v j*L (endUnitAxis j) i)=L v i at E
  have C : (∑ j : Ix3,L (endUnitAxis j) i*v j)=∑ j : Ix3,v j*L (endUnitAxis j) i :=
    Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  exact C.trans E

def actualNativeSpatialMetricPull (h : SpatialCov2) (F : SpaceModel→SpaceModel)
    (x : SpaceModel) : SpinRealMatrix :=
  (actualSpatialTransferMatrix (fderiv ℝ F x)).transpose*h (F x)*
    actualSpatialTransferMatrix (fderiv ℝ F x)

theorem actual_native_spatial_pull_reads_true_metric_pair
    (h : SpatialCov2) (F : SpaceModel→SpaceModel) (x : SpaceModel) (i j : Ix3) :
    actualNativeSpatialMetricPull h F x i j=
      endMatrixPair (h (F x)) (fderiv ℝ F x (endUnitAxis i)) (fderiv ℝ F x (endUnitAxis j)) := by
  unfold actualNativeSpatialMetricPull endMatrixPair
  simp only [Matrix.mul_apply,Matrix.transpose_apply,actual_spatial_transfer_axis,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem actual_native_spatial_same_volume_density
    (h : SpatialCov2) (F : SpaceModel→SpaceModel) (x : SpaceModel)
    (positive : 0≤(h (F x)).det) :
    Tod4.actualHorizontalChartDensity (actualNativeSpatialMetricPull h F) x=
      |(fderiv ℝ F x).det| * Tod4.actualHorizontalChartDensity h (F x) := by
  let J := actualSpatialTransferMatrix (fderiv ℝ F x)
  let A := h (F x)
  have T : (J.transpose*A*J).det=J.det^2*A.det := by
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    ring
  have G : 0≤(J.transpose*A*J).det := by
    rw [T]
    exact mul_nonneg (sq_nonneg _) positive
  have E := chartVolume_pullback A J
  rw [abs_of_nonneg positive,abs_of_nonneg G,actual_spatial_transfer_det] at E
  exact E

theorem actual_native_spatial_chart_volume_transport
    (h : SpatialCov2) (F : SpaceModel→SpaceModel) {D : Set SpaceModel}
    (hD : MeasurableSet D) (hI : MeasurableSet (F '' D))
    (Fd : ∀ x∈D,DifferentiableAt ℝ F x) (Fi : InjOn F D)
    (pos : ∀ x∈D,0≤(h (F x)).det) :
    (volume.withDensity (fun x=>ENNReal.ofReal (Tod4.actualHorizontalChartDensity
      (actualNativeSpatialMetricPull h F) x))) D=
      (volume.withDensity (fun y=>ENNReal.ofReal (Tod4.actualHorizontalChartDensity h y))) (F '' D) :=
  nullArea_density_transport volume hD hI (fun x hx=>(Fd x hx).hasFDerivAt.hasFDerivWithinAt)
    Fi _ _ (fun x hx=>actual_native_spatial_same_volume_density h F x (pos x hx))

theorem actual_native_spatial_chart_signed_integral_transport
    (h : SpatialCov2) (F : SpaceModel→SpaceModel) {D : Set SpaceModel}
    (hD : MeasurableSet D) (Fd : ∀ x∈D,DifferentiableAt ℝ F x) (Fi : InjOn F D)
    (pos : ∀ x∈D,0≤(h (F x)).det) (j : SpaceModel→ℝ) :
    (∫ y in F '' D,Tod4.actualHorizontalChartDensity h y*j y)=
      ∫ x in D,Tod4.actualHorizontalChartDensity (actualNativeSpatialMetricPull h F) x*j (F x) := by
  have E := (rayFlux_chart_area_change volume hD (fun x hx=>(Fd x hx).hasFDerivAt.hasFDerivWithinAt) Fi
    (fun y=>Tod4.actualHorizontalChartDensity h y*j y)).2
  rw [E]
  apply setIntegral_congr_fun hD
  intro x hx
  change |(fderiv ℝ F x).det| * (Tod4.actualHorizontalChartDensity h (F x)*j (F x))=
    Tod4.actualHorizontalChartDensity (actualNativeSpatialMetricPull h F) x*j (F x)
  rw [actual_native_spatial_same_volume_density h F x (pos x hx)]
  ring

#print axioms actual_spatial_transfer_vector
#print axioms actual_native_spatial_pull_reads_true_metric_pair
#print axioms actual_native_spatial_chart_volume_transport
#print axioms actual_native_spatial_chart_signed_integral_transport
end
end EMClassification.Tod3.SpinClifford
