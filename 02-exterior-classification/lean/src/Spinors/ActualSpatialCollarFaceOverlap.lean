import integration_tod3.SpinActualSpatialPhysicalDivergence
import integration_tod3.SpinActualNativeCollarDivergence

/-! True outward normal-area flux across a spatial collar's angular
rechart with its original radial variable fixed. The signed flux
uses the same physical h and V, and angular Haar change of variables
keeps the endpoint contribution independent of a sphere atlas. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter MeasureTheory Tod4 SpinCompactness
open scoped BigOperators
noncomputable section

theorem actual_spatial_metric_pull_quadratic
    (A J : SpinRealMatrix) (v : Tangent) :
    spinPhysicalQuadratic (J.transpose*A*J) v=spinPhysicalQuadratic A (J.mulVec v) := by
  have f1 : Fin.succ (0:Fin 2)=(1:Fin 3) := rfl
  have f2 : (Fin.succ (0:Fin 1)).succ=(2:Fin 3) := rfl
  simp only [spinPhysicalQuadratic,Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
    Fin.sum_univ_succ,Fin.sum_univ_zero,f1,f2,add_zero]
  ring

theorem actual_spatial_metric_pull_positive
    (A J : SpinRealMatrix) (u : IsUnit J.det)
    (po : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic A v) (v : Tangent) (vn : v≠0) :
    0<spinPhysicalQuadratic (J.transpose*A*J) v := by
  rw [actual_spatial_metric_pull_quadratic]
  apply po
  intro h
  have D : (J⁻¹).mulVec (J.mulVec v)=v := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ u,Matrix.one_mulVec]
  rw [h,Matrix.mulVec_zero] at D
  exact vn D.symm

theorem actual_spatial_collar_axis_component_rechart
    (F : SpaceModel→SpaceModel) (V : SpaceModel→Tangent) (x : SpaceModel)
    (u : IsUnit (actualSpatialJacobian F x).det)
    (radial : ∀ k,actualSpatialJacobian F x 2 k=(1:SpinRealMatrix) 2 k) :
    actualNativeSpatialVectorPull F V x 2=V (F x) 2 := by
  let J := actualSpatialJacobian F x
  let Y := actualNativeSpatialVectorPull F V x
  have E : J.mulVec Y=V (F x) := by
    change J.mulVec ((J⁻¹).mulVec (V (F x)))=_
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ u,Matrix.one_mulVec]
  have R := congrFun E 2
  change (∑ k : Ix3,J 2 k*Y k)=V (F x) 2 at R
  simp_rw [show ∀ k,J 2 k=(1:SpinRealMatrix) 2 k from radial] at R
  change (1:SpinRealMatrix).mulVec Y 2 = _ at R
  rwa [Matrix.one_mulVec] at R

theorem actual_spatial_collar_physical_face_rechart
    (h : SpatialCov2) (F : SpaceModel→SpaceModel) (V : SpaceModel→Tangent) (x : SpaceModel)
    (u : IsUnit (actualSpatialJacobian F x).det)
    (radial : ∀ k,actualSpatialJacobian F x 2 k=(1:SpinRealMatrix) 2 k)
    (s : ∀ i j,h (F x) i j=h (F x) j i)
    (p : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h (F x)) v) :
    let A := actualNativeSpatialMetricPull h F x
    let B := h (F x)
    nativeSpinFaceMetricArea A*nativeSpinMetricPair A
      (actualNativeSpatialVectorPull F V x) (nativeSpinFaceNormal A)=
      |(fderiv ℝ F x).det| * (nativeSpinFaceMetricArea B*nativeSpinMetricPair B
        (V (F x)) (nativeSpinFaceNormal B)) := by
  dsimp only
  let J := actualSpatialJacobian F x
  let A := actualNativeSpatialMetricPull h F x
  let B := h (F x)
  have S : B.transpose=B := Matrix.ext (fun i j=>s j i)
  have sy : A.transpose=A := by
    change (J.transpose*B*J).transpose=J.transpose*B*J
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,S,Matrix.mul_assoc]
  have ps : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic A v := actual_spatial_metric_pull_positive B J u p
  have H := actual_spin_coframe_gram_positive B s p
  have d : 0≤B.det := by rw [←H.1,Matrix.det_mul,Matrix.det_transpose]; exact mul_nonneg H.2.le H.2.le
  rw [actual_native_spin_face_flux A (fun i j=>congrArg (fun M : SpinRealMatrix=>M j i) sy) ps,
    actual_native_spin_face_flux B s p,actual_spatial_collar_axis_component_rechart F V x u radial]
  change actualHorizontalChartDensity (actualNativeSpatialMetricPull h F) x*V (F x) 2=
    |(fderiv ℝ F x).det| * (actualHorizontalChartDensity h (F x)*V (F x) 2)
  rw [actual_native_spatial_same_volume_density h F x d]
  ring

theorem actual_spatial_collar_signed_face_integral_rechart
    (h : SpatialCov2) (F : SpaceModel→SpaceModel) (V : SpaceModel→Tangent)
    (φ : (ℝ×ℝ)→(ℝ×ℝ)) (t : ℝ) {D : Set (ℝ×ℝ)}
    (hD : MeasurableSet D) (φd : ∀ q∈D,DifferentiableAt ℝ φ q) (φi : InjOn φ D)
    (read : ∀ q∈D,F (actualSpaceCubeCL.symm (q,t))=actualSpaceCubeCL.symm (φ q,t))
    (unit : ∀ q∈D,IsUnit (actualSpatialJacobian F (actualSpaceCubeCL.symm (q,t))).det)
    (rd : ∀ q∈D,∀ k,actualSpatialJacobian F (actualSpaceCubeCL.symm (q,t)) 2 k=(1:SpinRealMatrix) 2 k)
    (det : ∀ q∈D,(fderiv ℝ F (actualSpaceCubeCL.symm (q,t))).det=(fderiv ℝ φ q).det)
    (s : ∀ y i j,h y i j=h y j i)
    (p : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v) :
    (∫ q in φ '' D,actualNativeSpinCollarFace h V t q)=
      ∫ q in D,actualNativeSpinCollarFace (actualNativeSpatialMetricPull h F)
        (actualNativeSpatialVectorPull F V) t q := by
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let _ : μ.IsAddHaarMeasure := by unfold μ; infer_instance
  have T := (rayFlux_chart_area_change μ hD (fun q hq=>(φd q hq).hasFDerivAt.hasFDerivWithinAt)
    φi (actualNativeSpinCollarFace h V t)).2
  change (∫ q in φ '' D,actualNativeSpinCollarFace h V t q ∂μ)=
    ∫ q in D,actualNativeSpinCollarFace (actualNativeSpatialMetricPull h F)
      (actualNativeSpatialVectorPull F V) t q ∂μ
  rw [T]
  apply setIntegral_congr_fun hD
  intro q hq
  let x := actualSpaceCubeCL.symm (q,t)
  have E := actual_spatial_collar_physical_face_rechart h F V x (unit q hq) (rd q hq)
    (s (F x)) (p (F x))
  dsimp only at E
  rw [show (fderiv ℝ F x).det=(fderiv ℝ φ q).det from det q hq,
    show F x=actualSpaceCubeCL.symm (φ q,t) from read q hq] at E
  exact E.symm

#print axioms actual_spatial_collar_axis_component_rechart
#print axioms actual_spatial_collar_physical_face_rechart
#print axioms actual_spatial_collar_signed_face_integral_rechart
end
end EMClassification.Tod3.SpinClifford

