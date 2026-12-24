import integration_tod3.RestActualMassSphereAreaConormal
import integration_tod3.RestActualMassPositiveAtlas

/-! Pointwise physical coarea identity for an actual inner collar
with the axial coordinate s=x⁰. The derivative of χ(s) sees
exactly the actual induced two-area times the normal flux of the
same physical spatial vector, including its full shift terms. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

def restMassInnerFaceCovector : Ix3→ℝ := Pi.single 0 1

def restMassInnerFaceArea (h : SpatialCov2) (x : SpaceModel) : ℝ :=
  restMassNativeSphereTangentGramArea (h x) 1

def restMassInnerFaceUnitNormal (h : SpatialCov2) (x : SpaceModel) (i : Ix3) : ℝ :=
  ((h x)⁻¹.mulVec restMassInnerFaceCovector) i /
    Real.sqrt (restMassNativeRadialInverseNormalSquare (h x) 1)

def restMassInnerFacePair (h : SpatialCov2) (X : SpaceModel→Ix3→ℝ) (x : SpaceModel) : ℝ :=
  ∑ i : Ix3,∑ j : Ix3,X x i*h x i j*restMassInnerFaceUnitNormal h x j

theorem rest_mass_actual_inner_coordinate_face_area_and_normal_current
    (h : SpatialCov2) (X : SpaceModel→Ix3→ℝ) (x : SpaceModel)
    (det : 0<(h x).det) (pos : ∀ v : Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (h x) v) :
    restMassInnerFaceArea h x*restMassInnerFacePair h X x=
      actualHorizontalChartDensity h x*X x 0 := by
  let n := restMassInnerFaceCovector
  have n0 : n≠0 := by
    intro h
    have e := congrFun h 0
    simp [n,restMassInnerFaceCovector] at e
  have P := rest_mass_actual_inverse_positive_of_same_spatial_metric (h x)
    (isUnit_iff_ne_zero.mpr det.ne') pos n n0
  have R : 0<∑ i : Ix3,n i*((h x)⁻¹ *ᵥ n) i := by
    unfold spinPhysicalQuadratic at P
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
    convert P using 1
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
  have H (i : Ix3) : n i=(1:Matrix Ix3 Ix3 ℝ) i 0 := by
    unfold n restMassInnerFaceCovector
    simp [Pi.single_apply,Matrix.one_apply]
  have T := rest_mass_graph_sphere_physical_area_normal_product (h x) 1 det (by simp) n H R (X x) 1
  simp only [one_pow,one_mul] at T
  change restMassInnerFaceArea h x*restMassInnerFacePair h X x=
    actualHorizontalChartDensity h x*(∑ i : Ix3,X x i*n i) at T
  have E : (∑ i : Ix3,X x i*n i)=X x 0 := by
    unfold n restMassInnerFaceCovector
    simp [Pi.single_apply]
  rw [E] at T
  exact T

theorem rest_mass_actual_inner_axial_cutoff_derivative
    (χ : ℝ→ℝ) (x : SpaceModel) (hχ : DifferentiableAt ℝ χ (x 0)) (i : Ix3) :
    normCutSpatialPartial (fun y : SpaceModel=>χ (y 0)) x i=
      if i=0 then deriv χ (x 0) else 0 := by
  let P : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) 0
  have D := hχ.hasDerivAt.hasFDerivAt.comp x P.hasFDerivAt
  change HasFDerivAt (fun y : SpaceModel=>χ (y 0)) _ x at D
  unfold normCutSpatialPartial
  rw [D.fderiv]
  change (P (endUnitAxis i))*deriv χ (x 0)=_
  change (if i=0 then (1:ℝ) else 0)*deriv χ (x 0)=_
  by_cases h : i=0 <;> simp [h]

theorem rest_mass_actual_inner_coarea_current_before_true_integration
    (h : SpatialCov2) (X : SpaceModel→Ix3→ℝ) (χ : ℝ→ℝ) (x : SpaceModel)
    (det : 0<(h x).det) (pos : ∀ v : Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (h x) v)
    (hχ : DifferentiableAt ℝ χ (x 0)) :
    (∑ i : Ix3,normCutSpatialPartial (fun y : SpaceModel=>χ (y 0)) x i*
      (actualHorizontalChartDensity h x*X x i))=
      deriv χ (x 0)*(restMassInnerFaceArea h x*restMassInnerFacePair h X x) := by
  simp_rw [rest_mass_actual_inner_axial_cutoff_derivative χ x hχ]
  rw [rest_mass_actual_inner_coordinate_face_area_and_normal_current h X x det pos]
  simp

#print axioms rest_mass_actual_inner_coordinate_face_area_and_normal_current
#print axioms rest_mass_actual_inner_axial_cutoff_derivative
#print axioms rest_mass_actual_inner_coarea_current_before_true_integration
end
end EMClassification.Tod3.RestHarmonic
