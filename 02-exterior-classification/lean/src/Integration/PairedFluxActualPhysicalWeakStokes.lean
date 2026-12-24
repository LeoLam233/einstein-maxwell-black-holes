import integration_tod3.PairedFluxActualNativeWeakDensity
import integration_tod3.PairedFluxActualWeakCollarIntegrable
import integration_tod3.SpinActualNativeCollarDivergence

/-! Physical Stokes for the true switched scalar current in C30R.
The volume, divergence and normal-area boundary use the same h
and original chart, including on the measurable tie set. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeSwitchIntrinsicDensity (h : SpatialCov2) (A B : SpaceModel→ℝ)
    (E J : SpaceModel→Tangent) (x : SpaceModel) : ℝ :=
  dot (actualNativeSwitchScalar A B x) (E x)+
    max (A x) (B x)*actualHorizontalIntrinsicDivergence h E x+
    actualHorizontalIntrinsicDivergence h J x

def actualNativeSwitchVector (A B : SpaceModel→ℝ) (E J : SpaceModel→Tangent)
    (x : SpaceModel) : Tangent :=
  (max (A x) (B x)) • E x+J x

theorem actual_native_switch_stokes_physical_collar
    (h : SpatialCov2) (H : ∀ i j,ContDiff ℝ ∞ (fun y=>h y i j))
    (sy : ∀ y i j,h y i j=h y j i)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (A B : SpaceModel→ℝ) (E J : SpaceModel→Tangent)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hE : ∀ i,ContDiff ℝ ∞ (fun y=>E y i)) (hJ : ∀ i,ContDiff ℝ ∞ (fun y=>J y i))
    (l u k v a b : ℝ) (lu : l≤u) (kv : k≤v) (ab : a≤b)
    (edge₁ : ∀ y z,
      actualCubeSwitchFlux (A ∘ actualSpaceCubeCL.symm) (B ∘ actualSpaceCubeCL.symm)
        (actualNativeSwitchWeightedVector h E) (actualNativeSwitchWeightedVector h J) 0 ((u,y),z)=
      actualCubeSwitchFlux (A ∘ actualSpaceCubeCL.symm) (B ∘ actualSpaceCubeCL.symm)
        (actualNativeSwitchWeightedVector h E) (actualNativeSwitchWeightedVector h J) 0 ((l,y),z))
    (edge₂ : ∀ x z,
      actualCubeSwitchFlux (A ∘ actualSpaceCubeCL.symm) (B ∘ actualSpaceCubeCL.symm)
        (actualNativeSwitchWeightedVector h E) (actualNativeSwitchWeightedVector h J) 1 ((x,v),z)=
      actualCubeSwitchFlux (A ∘ actualSpaceCubeCL.symm) (B ∘ actualSpaceCubeCL.symm)
        (actualNativeSwitchWeightedVector h E) (actualNativeSwitchWeightedVector h J) 1 ((x,k),z)) :
    let R := actualNativeSpinCollarBox l u k v a b
    let μ := (actualSpinRectMeasure l u).prod (actualSpinRectMeasure k v)
    let V := actualNativeSwitchVector A B E J
    (∫ x in actualSpaceCubeEquiv ⁻¹' R,
      actualHorizontalChartDensity h x*actualNativeSwitchIntrinsicDensity h A B E J x)=
      (∫ q,actualNativeSpinCollarFace h V b q ∂μ)-
        (∫ q,actualNativeSpinCollarFace h V a q ∂μ) := by
  dsimp only
  let R := actualNativeSpinCollarBox l u k v a b
  let μ := (actualSpinRectMeasure l u).prod (actualSpinRectMeasure k v)
  let ν := actualSpinRectMeasure a b
  let L := actualSpaceCubeCL
  let ρ := actualHorizontalChartDensity h
  let U := A ∘ L.symm
  let W := B ∘ L.symm
  let e := actualNativeSwitchWeightedVector h E
  let j := actualNativeSwitchWeightedVector h J
  let V := actualNativeSwitchVector A B E J
  have det (x : SpaceModel) : 0<(h x).det := by
    obtain ⟨G,p⟩ := actual_spin_coframe_gram_positive (h x) (sy x) (po x)
    rw [←G,Matrix.det_mul,Matrix.det_transpose]
    exact mul_pos p p
  have ρC : ContDiff ℝ ∞ ρ := contDiffOn_univ.mp
    ((actualMatrix_det_contDiffOn univ h (fun i j=>(H i j).contDiffOn)).sqrt (fun y _=>(det y).ne'))
  have eC (i : Ix3) : ContDiff ℝ ∞ (e i) := (ρC.mul (hE i)).comp L.symm.contDiff
  have jC (i : Ix3) : ContDiff ℝ ∞ (j i) := (ρC.mul (hJ i)).comp L.symm.contDiff
  have F := actualCube_switch_weak_box_faces_without_integrability_premise U W e j
    (hA.comp L.symm.contDiff) (hB.comp L.symm.contDiff) eC jC l u k v a b lu kv ab edge₁ edge₂
  have M : μ.prod ν=cubeLebesgue.restrict R := by
    unfold μ ν actualSpinRectMeasure R actualNativeSpinCollarBox cubeLebesgue
    rw [Measure.prod_restrict,Measure.prod_restrict]
  have Rm : MeasurableSet R := (measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc
  change (∫ y,∑ i,actualCubeSwitchAxisDensity U W e j i y ∂μ.prod ν)=
    (∫ q,actualCubeSwitchFlux U W e j 2 (q,b) ∂μ)-
      (∫ q,actualCubeSwitchFlux U W e j 2 (q,a) ∂μ) at F
  rw [M,←(actual_spaceCubeEquiv_preserves_cube_restrict R Rm).integral_comp'
    (fun y=>∑ i,actualCubeSwitchAxisDensity U W e j i y)] at F
  have S : (fun x=>∑ i,actualCubeSwitchAxisDensity U W e j i (actualSpaceCubeEquiv x))=
      (fun x=>ρ x*actualNativeSwitchIntrinsicDensity h A B E J x) := by
    funext x
    rw [actual_spaceCubeEquiv_sameCL]
    exact actualCube_selected_density_same_native h x (fun i j=>(H i j).differentiable (by simp) x)
      (det x) (Filter.Eventually.of_forall (fun y=>Matrix.ext fun i j=>sy y j i)) A B E J
      (hA.differentiable (by simp) x) (hB.differentiable (by simp) x)
      (fun i=>(hE i).differentiable (by simp) x) (fun i=>(hJ i).differentiable (by simp) x)
  have trace (s : ℝ) (q : ℝ×ℝ) :
      actualCubeSwitchFlux U W e j 2 (q,s)=actualNativeSpinCollarFace h V s q := by
    let x := L.symm (q,s)
    change max (A x) (B x)*(ρ x*E x 2)+ρ x*J x 2=
      nativeSpinFaceMetricArea (h x)*nativeSpinMetricPair (h x) (V x) (nativeSpinFaceNormal (h x))
    rw [actual_native_spin_face_flux (h x) (sy x) (po x) (V x)]
    change max (A x) (B x)*(ρ x*E x 2)+ρ x*J x 2=ρ x*(max (A x) (B x)*E x 2+J x 2)
    ring
  simp only [S,trace] at F
  exact F

#print axioms actual_native_switch_stokes_physical_collar
end
end EMClassification.Tod3.SwitchedFlux
