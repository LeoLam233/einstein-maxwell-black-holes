import integration_tod3.SpinActualSpatialChartCurvature
import integration_tod3.SpinActualNativeFullScalarCurvature
import integration_tod3.SpinActualSpatialCollarFaceOverlap
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The same three-dimensional curvature scalar used in the
original spin book is invariant under a genuine nonlinear
spatial rechart. Both Ricci indices are covariant; the inverse
metric contraction is then an actual trace. -/
namespace EMClassification.Tod3.SpatialChartCovariance
open Set Filter SpinClifford
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000

def spatialNativeRicci (g : SpatialCov2) (x : SpaceModel) : Mat :=
  Matrix.of (fun a b=>∑ k,actualNativeOriginalRiemannMatrix g k b x k a)

theorem actual_spatial_ricci_trace_scalar
    (g : SpatialCov2) (x : SpaceModel) (sy : (g x).transpose=g x) :
    actualNativeFullScalarCurvature g x=Matrix.trace ((g x)⁻¹*spatialNativeRicci g x) := by
  have s : (((g x)⁻¹ : Mat)).transpose=(g x)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,sy]
  have s' (i j : Ix3) : ((g x)⁻¹ : Mat) i j=((g x)⁻¹ : Mat) j i :=
    congrFun (congrFun s j) i
  unfold actualNativeFullScalarCurvature spatialNativeRicci Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.of_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  rw [s' j k,mul_comm]

theorem actual_spatial_ricci_scalar_contraction_of_metric_pull
    (g J R : Mat) (u : IsUnit J.det) (d : IsUnit g.det) :
    Matrix.trace ((J.transpose*g*J)⁻¹*(J.transpose*R*J))=Matrix.trace (g⁻¹*R) := by
  let A := J.transpose*g*J
  let B := J⁻¹*g⁻¹*(J.transpose)⁻¹
  have Ut : IsUnit J.transpose.det := by simpa only [Matrix.det_transpose] using u
  have JR : J*J⁻¹=1 := Matrix.mul_nonsing_inv _ u
  have RJ : J⁻¹*J=1 := Matrix.nonsing_inv_mul _ u
  have Lt : J.transpose*(J.transpose)⁻¹=1 := Matrix.mul_nonsing_inv _ Ut
  have Rt : (J.transpose)⁻¹*J.transpose=1 := Matrix.nonsing_inv_mul _ Ut
  have H : IsUnit A.det := by
    unfold A
    rw [Matrix.det_mul,Matrix.det_mul]
    exact (Ut.mul d).mul u
  have Hop : A*B=1 := calc
    _=J.transpose*g*(J*J⁻¹)*g⁻¹*(J.transpose)⁻¹ := by unfold A B; noncomm_ring
    _=J.transpose*(g*g⁻¹)*(J.transpose)⁻¹ := by rw [JR,mul_one,mul_assoc J.transpose]
    _=1 := by rw [Matrix.mul_nonsing_inv _ d,mul_one,Lt]
  have Inv : A⁻¹=B := calc
    _=A⁻¹*(A*B) := by rw [Hop,mul_one]
    _=B := by rw [←mul_assoc,Matrix.nonsing_inv_mul _ H,one_mul]
  change Matrix.trace (A⁻¹*(J.transpose*R*J))=_
  rw [Inv]
  have E : B*(J.transpose*R*J)=J⁻¹*(g⁻¹*R)*J := by
    calc
      _=J⁻¹*g⁻¹*((J.transpose)⁻¹*J.transpose)*R*J := by unfold B; noncomm_ring
      _=_ := by rw [Rt,mul_one]; noncomm_ring
  rw [E,Matrix.trace_mul_comm,←mul_assoc,show J*J⁻¹=1 from JR,one_mul]

theorem actual_spatial_matrix_mul_smoothOn
    (A B : SpaceModel→Mat) (V : Set SpaceModel)
    (hA : ∀ a b,ContDiffOn ℝ ∞ (fun y=>A y a b) V)
    (hB : ∀ a b,ContDiffOn ℝ ∞ (fun y=>B y a b) V) (a b : Ix3) :
    ContDiffOn ℝ ∞ (fun y=>(A y*B y) a b) V := by
  change ContDiffOn ℝ ∞ (fun y=>∑ i,A y a i*B y i b) V
  exact ContDiffOn.sum (fun i _=>(hA a i).mul (hB i b))

theorem actual_spatial_ricci_and_scalar_pull
    (g : SpatialCov2) (f : SpaceModel→SpaceModel) (V Ω : Set SpaceModel)
    (hV : IsOpen V) (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f V) (fΩ : MapsTo f V Ω)
    (hJ : ∀ y∈V,IsUnit (actualChartJacobian f y).det)
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) Ω)
    (hs : ∀ y∈Ω,(g y).transpose=g y)
    (hp : ∀ y∈Ω,∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (g y) w)
    (x : SpaceModel) (hx : x∈V) :
    let J := actualChartJacobian f x
    spatialNativeRicci (actualCoordinatePull f g) x=J.transpose*spatialNativeRicci g (f x)*J ∧
      actualNativeFullScalarCurvature (actualCoordinatePull f g) x=actualNativeFullScalarCurvature g (f x) := by
  intro J
  let G := actualCoordinatePull f g
  let D := actualChartJacobian f
  have Gs (y : SpaceModel) (hy : y∈V) : (G y).transpose=G y := by
    unfold G actualCoordinatePull
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hs (f y) (fΩ hy),mul_assoc]
  have Gp (y : SpaceModel) (hy : y∈V) : ∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (G y) w :=
    actual_spatial_metric_pull_positive (g (f y)) (D y) (hJ y hy) (hp (f y) (fΩ hy))
  have Ds := actual_chartJacobian_smoothOn f V hV hf
  have B (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>g (f y) a b) V := (hg a b).comp hf fΩ
  have Gd (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>G y a b) V :=
    actual_spatial_matrix_mul_smoothOn _ D V
      (actual_spatial_matrix_mul_smoothOn (fun y=>(D y).transpose) (fun y=>g (f y)) V
        (fun a b=>Ds b a) B) Ds a b
  have d (y : SpaceModel) (hy : y∈Ω) : IsUnit (g y).det :=
    actual_native_spin_h_det_unit (g y) (fun a b=>congrFun (congrFun (hs y hy) b) a) (hp y hy)
  have RO (a b : Ix3) : actualCurvatureSlots g (f x) a b=actualNativeOriginalRiemannMatrix g a b (f x) :=
    actual_spatial_curvature_slots_are_original Ω hΩ g (f x) (fΩ hx) hg
      (fun y hy a b=>congrFun (congrFun (hs y hy) b) a) hp a b
  have RN (a b : Ix3) :
      actualCurvatureSlots G x a b=actualNativeOriginalRiemannMatrix G a b x :=
    actual_spatial_curvature_slots_are_original V hV G x hx Gd
      (fun y hy a b=>congrFun (congrFun (Gs y hy) b) a) Gp a b
  have R (i j : Ix3) : actualNativeOriginalRiemannMatrix G i j x=
      pulledCurvatureSlots J J⁻¹ (fun a b=>actualNativeOriginalRiemannMatrix g a b (f x)) i j := by
    have B := actual_coordinate_curvature_pull g f V Ω hV hΩ hf fΩ hJ hg hs d x hx i j
    change actualCurvatureSlots G x i j=pulledCurvatureSlots J J⁻¹ (actualCurvatureSlots g (f x)) i j at B
    have E : actualCurvatureSlots g (f x)=(fun a b=>actualNativeOriginalRiemannMatrix g a b (f x)) :=
      funext (fun a=>funext (RO a))
    rw [RN,E] at B
    exact B
  have Rb : spatialNativeRicci G x=J.transpose*spatialNativeRicci g (f x)*J := by
    ext i j
    unfold spatialNativeRicci
    simp only [Matrix.of_apply,R]
    exact actual_pulled_curvature_Ricci_trace J J⁻¹
      (fun a b=>actualNativeOriginalRiemannMatrix g a b (f x)) (Matrix.mul_nonsing_inv _ (hJ x hx)) i j
  refine ⟨Rb,?_⟩
  rw [actual_spatial_ricci_trace_scalar G x (Gs x hx),actual_spatial_ricci_trace_scalar g (f x) (hs _ (fΩ hx)),Rb]
  exact actual_spatial_ricci_scalar_contraction_of_metric_pull (g (f x)) J (spatialNativeRicci g (f x))
    (hJ x hx) (d _ (fΩ hx))

#print axioms actual_spatial_ricci_trace_scalar
#print axioms actual_spatial_ricci_scalar_contraction_of_metric_pull
#print axioms actual_spatial_ricci_and_scalar_pull
end
end EMClassification.Tod3.SpatialChartCovariance