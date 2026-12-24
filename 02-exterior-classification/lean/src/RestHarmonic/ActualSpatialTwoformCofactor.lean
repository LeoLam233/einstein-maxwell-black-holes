import integration_tod3.RestActualSpatialGlobalCompactStokes
import integration_tod3.SpinActualSpatialPiolaDivergence

/-! A real two-form's three cyclic components are its vector
density in the true oriented chart. The exact cofactor identity
matches both orientation signs, so no sign can be chosen after
the common physical flux has already been formed. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford Matrix
open scoped Topology BigOperators Matrix ContDiff Manifold
noncomputable section
set_option autoImplicit false

def restActualSpatialCyclicDensity (B : SpinRealMatrix) (i : Ix3) : ℝ :=
  B (actualSpatialNext i) (actualSpatialPrev i)

theorem rest_actual_spatial_cyclic_density_true_covariance
    (B J : SpinRealMatrix) (alt : ∀ i j,B i j= -B j i) :
    restActualSpatialCyclicDensity (J.transpose*B*J)=
      J.adjugate.mulVec (restActualSpatialCyclicDensity B) := by
  have zero (i : Ix3) : B i i=0 := by linarith only [alt i i]
  funext i
  unfold restActualSpatialCyclicDensity
  simp only [Matrix.mulVec,dotProduct,actual_spatial_positive_adjugate_cyclic]
  fin_cases i <;>
    norm_num [actualSpatialNext,actualSpatialPrev,Matrix.mul_apply,Matrix.transpose_apply,
      Fin.sum_univ_three,zero,alt 1 0,alt 0 2,alt 2 1] <;> ring

theorem rest_actual_oriented_spatial_cyclic_true_vector_coordinates
    (h B J : SpinRealMatrix) (σ σ' : ℝ)
    (hdet : 0<h.det) (Junit : IsUnit J.det)
    (ori : σ*J.det=σ'*|J.det|)
    (alt : ∀ i j,B i j= -B j i) :
    let h' := J.transpose*h*J
    let B' := J.transpose*B*J
    let Z := fun i : Ix3=>σ'*restActualSpatialCyclicDensity B i/Real.sqrt h.det
    let Z' := fun i : Ix3=>σ*restActualSpatialCyclicDensity B' i/Real.sqrt h'.det
    J.mulVec Z'=Z := by
  let h' := J.transpose*h*J
  let B' := J.transpose*B*J
  let r := Real.sqrt h.det
  let r' := Real.sqrt h'.det
  let Z := fun i : Ix3=>σ'*restActualSpatialCyclicDensity B i/r
  let Z' := fun i : Ix3=>σ*restActualSpatialCyclicDensity B' i/r'
  have r0 : 0<r := Real.sqrt_pos_of_pos hdet
  have d : h'.det=(J.det)^2*h.det := by unfold h'; rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]; ring
  have e : r'=|J.det| * r := by
    unfold r' r
    rw [d,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  have D : Z'=(σ/r') • (J.adjugate.mulVec (restActualSpatialCyclicDensity B)) := by
    funext i
    change σ*restActualSpatialCyclicDensity B' i/r'=(σ/r')*(J.adjugate.mulVec
      (restActualSpatialCyclicDensity B)) i
    have R := congrFun (rest_actual_spatial_cyclic_density_true_covariance B J alt) i
    change restActualSpatialCyclicDensity B' i=_ at R
    rw [R]
    ring
  change J.mulVec Z'=Z
  rw [D,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_adjugate,
    Matrix.smul_mulVec,Matrix.one_mulVec,smul_smul]
  have Q : (σ/r')*J.det=σ'/r := by
    rw [e]
    calc
      _=(σ*J.det)/(|J.det| * r) := by ring
      _=(σ'*|J.det|)/(|J.det| * r) := by rw [ori]
      _=_ := by field_simp [abs_ne_zero.mpr Junit.ne_zero,r0.ne']
  rw [Q]
  funext i
  change (σ'/r)*restActualSpatialCyclicDensity B i=Z i
  unfold Z
  ring

theorem rest_actual_native_global_cutoffs_compatible
    {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M]
    (A : ActualSpatialMetricAtlas M)
    (h : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (φ : M→ℝ) (φC : ContMDiff CutModel 𝓘(ℝ) ∞ φ) :
    restActualSpatialWrittenSmooth A φ := by
  intro p
  exact contMDiffOn_iff_contDiffOn.mp
    ((φC.contMDiffOn : ContMDiffOn CutModel 𝓘(ℝ) ∞ φ univ).comp (h p) (fun _ _=>mem_univ _))

#print axioms rest_actual_spatial_cyclic_density_true_covariance
#print axioms rest_actual_oriented_spatial_cyclic_true_vector_coordinates
#print axioms rest_actual_native_global_cutoffs_compatible
end
end EMClassification.Tod3.RestHarmonic
