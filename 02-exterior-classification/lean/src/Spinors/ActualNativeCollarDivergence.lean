import integration_tod3.SpinActualNativeCollarFTC
import integration_tod3.SpinActualNativeFaceFlux
import integration_tod3.SpinActualNativeGreenSmooth

/-! Actual 3D chart Gauss identity for the original h collar. Its
volume is the original SpaceModel measure times sqrt det h, and
its two end fluxes use the induced surface area and true unit
normal. Both are proved to be the coefficients in the product FTC. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter MeasureTheory Function SpinCompactness SpinWeak Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeSpinCollarBox (l u k v a b : ℝ) : Set CubePoint :=
  (Ioc l u ×ˢ Ioc k v) ×ˢ Ioc a b

def actualNativeSpinCollarWeightedField (h : SpatialCov2) (V : SpaceModel→Tangent) (i : Ix3)
    (y : CubePoint) : ℝ :=
  actualHorizontalChartDensity h (actualSpaceCubeCL.symm y)*(V (actualSpaceCubeCL.symm y) i)

def actualNativeSpinCollarFace (h : SpatialCov2) (V : SpaceModel→Tangent) (s : ℝ)
    (q : ℝ×ℝ) : ℝ :=
  let x := actualSpaceCubeCL.symm (q,s)
  nativeSpinFaceMetricArea (h x)*nativeSpinMetricPair (h x) (V x) (nativeSpinFaceNormal (h x))

theorem actual_native_spin_collar_divergence_theorem
    (h : SpatialCov2) (H : ∀ i j,ContDiff ℝ ∞ (fun y=>h y i j))
    (sy : ∀ y i j,h y i j=h y j i)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (V : SpaceModel→Tangent) (VC : ∀ i,ContDiff ℝ ∞ (fun y=>V y i))
    (l u k v a b : ℝ) (lu : l≤u) (kv : k≤v) (ab : a≤b)
    (edge₁ : ∀ y z,actualNativeSpinCollarWeightedField h V 0 ((u,y),z)=
      actualNativeSpinCollarWeightedField h V 0 ((l,y),z))
    (edge₂ : ∀ x z,actualNativeSpinCollarWeightedField h V 1 ((x,v),z)=
      actualNativeSpinCollarWeightedField h V 1 ((x,k),z)) :
    let B := actualNativeSpinCollarBox l u k v a b
    let μ := (actualSpinRectMeasure l u).prod (actualSpinRectMeasure k v)
    (∫ x in actualSpaceCubeEquiv ⁻¹' B,
      actualHorizontalChartDensity h x*actualHorizontalIntrinsicDivergence h V x)=
      (∫ q,actualNativeSpinCollarFace h V b q ∂μ)-
        (∫ q,actualNativeSpinCollarFace h V a q ∂μ) := by
  dsimp only
  let B := actualNativeSpinCollarBox l u k v a b
  let W := actualNativeSpinCollarWeightedField h V
  let L := actualSpaceCubeCL
  let μ := (actualSpinRectMeasure l u).prod (actualSpinRectMeasure k v)
  let ν := actualSpinRectMeasure a b
  let ρ := actualHorizontalChartDensity h
  have det (x : SpaceModel) : 0<(h x).det := by
    obtain ⟨G,p⟩ := actual_spin_coframe_gram_positive (h x) (sy x) (po x)
    rw [←G,Matrix.det_mul,Matrix.det_transpose]
    exact mul_pos p p
  have ρC : ContDiff ℝ ∞ ρ := contDiffOn_univ.mp
    ((actualMatrix_det_contDiffOn univ h (fun i j=>(H i j).contDiffOn)).sqrt (fun y _=>(det y).ne'))
  have mC (i : Ix3) : ContDiff ℝ ∞ (fun y=>ρ y*V y i) := ρC.mul (VC i)
  have WC (i : Ix3) : ContDiff ℝ ∞ (W i) := (mC i).comp L.symm.contDiff
  have eq (x : SpaceModel) :
      (∑ i,chartDirectional (cubeCoordinate i) (W i) (L x))=
        ρ x*actualHorizontalIntrinsicDivergence h V x := by
    have E (i : Ix3) : chartDirectional (cubeCoordinate i) (W i) (L x)=
        normCutSpatialPartial (fun y=>ρ y*V y i) x i :=
      actual_native_spin_scalar_partial_transport (fun y=>ρ y*V y i) x i
        ((mC i).differentiable (by simp) x)
    simp only [E]
    have G := actualHorizontal_density_divergence_true h V x (det x)
      (fun i j=>(H i j).differentiable (by simp) x)
      (Filter.Eventually.of_forall (fun y=>Matrix.ext fun i j=>sy y j i))
      (fun i=>(VC i).differentiable (by simp) x)
    simpa only [actualHorizontal_axes_same_as_intrinsic,normCutSpatialPartial] using G
  have K : MeasurableSet B :=
    (measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc
  have M : μ.prod ν=cubeLebesgue.restrict B := by
    unfold μ ν actualSpinRectMeasure B actualNativeSpinCollarBox cubeLebesgue
    rw [Measure.prod_restrict,Measure.prod_restrict]
  have gauss := actual_spin_collar_box_FTC W WC l u k v a b lu kv ab edge₁ edge₂
  dsimp only at gauss
  change (∫ p,∑ i,chartDirectional (cubeCoordinate i) (W i) p ∂μ.prod ν)=
    (∫ q,W 2 (q,b) ∂μ)-(∫ q,W 2 (q,a) ∂μ) at gauss
  rw [M,←(actual_spaceCubeEquiv_preserves_cube_restrict B K).integral_comp'
    (fun y=>∑ i,chartDirectional (cubeCoordinate i) (W i) y)] at gauss
  have X : (fun x=>∑ i,chartDirectional (cubeCoordinate i) (W i) (actualSpaceCubeEquiv x))=
      (fun x=>ρ x*actualHorizontalIntrinsicDivergence h V x) := by
    funext x
    rw [actual_spaceCubeEquiv_sameCL]
    exact eq x
  have F (s : ℝ) (q : ℝ×ℝ) : actualNativeSpinCollarFace h V s q=W 2 (q,s) :=
    actual_native_spin_face_flux (h (L.symm (q,s))) (sy _) (po _) (V (L.symm (q,s)))
  simp only [X] at gauss
  simpa only [F] using gauss

#print axioms actual_native_spin_collar_divergence_theorem
end
end EMClassification.Tod3.SpinClifford
