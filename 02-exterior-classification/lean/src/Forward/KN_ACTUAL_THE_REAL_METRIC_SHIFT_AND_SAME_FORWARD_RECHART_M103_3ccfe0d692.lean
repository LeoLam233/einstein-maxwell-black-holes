import TOD2_FORWARD_KN_ACTUAL_ONE_GENUINE_NATIVE_STATIONARY_ROOM_RETAINS_THE_ORIGINAL_FOUR_DIMENSIONAL_ELECTROVAC_TENSORS_WHILE_ITS_OWN_NORMAL_QUOTIE_HB8D367A95A_M102
import integration_tod3.SpinActualSpatialCollarFaceOverlap
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic PairedGeometry SpinClifford SpatialChartCovariance Matrix
open scoped Matrix BigOperators Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem kn_actual_the_real_normal_spatial_metric_shift_and_curvature_fields_have_all_true_first_jets_and_positivity_throughout_the_original_positive_coordinate_window_without_any_new_coefficient_assumptions
    (f:SpaceModel→SpaceModel) (fs:ContDiff ℝ ∞ f) (V:Set SpaceModel) (h:SpatialCov2)
    (X:SpaceModel→V3) (Q:SpaceModel→SpinRealMatrix) (jd:∀y∈V,0<(actualSpatialJacobian f y).det)
    (hs:∀y∈V,∀i j,ContDiffAt ℝ ∞ (fun z=>h z i j) (f y)) (xs:∀y∈V,∀i,ContDiffAt ℝ ∞ (fun z=>X z i) (f y))
    (qs:∀y∈V,∀i j,ContDiffAt ℝ ∞ (fun z=>Q z i j) (f y)) (sy:∀y∈V,(h (f y)).transpose=h (f y))
    (po:∀y∈V,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h (f y)) v):
    let J:=actualSpatialJacobian f
    let k:=actualCoordinatePull f h
    let X':=fun y=> (J y)⁻¹ *ᵥ X (f y)
    let c':=fun y=>horizontalCurvatureDensityRead (actualHorizontalChartDensity k y) ((J y).transpose*Q (f y)*J y)
    (∀i j,ContDiffOn ℝ ∞ (fun y=>k y i j) V) ∧ (∀i,ContDiffOn ℝ ∞ (fun y=>X' y i) V) ∧
      (∀i,ContDiffOn ℝ ∞ (fun y=>c' y i) V) ∧
      ∀y∈V,(k y).transpose=k y ∧ 0<(k y).det ∧ ∀v:Tangent,v≠0→0<spinPhysicalQuadratic (k y) v:=by
  intro J k X' c'
  have JJ(y:SpaceModel):J y=actualChartJacobian f y:=by
    ext a i
    exact (actual_spatial_transfer_axis (fderiv ℝ f y) a i).trans (actual_axis_jacobian f y (fs.differentiable (by simp) y) a i).symm
  have eq(y:SpaceModel):k y=(J y).transpose*h (f y)*J y:=by
    change (actualChartJacobian f y).transpose*h (f y)*actualChartJacobian f y=_
    rw [←JJ y]
  have js(a i:Ix3):ContDiffOn ℝ ∞ (fun y=>J y a i) V:=by
    let L: (SpaceModel→L[ℝ]SpaceModel)→L[ℝ]ℝ:=(PiLp.proj 2 (fun _:Ix3=>ℝ) a).comp (ContinuousLinearMap.apply ℝ SpaceModel (endUnitAxis i))
    have val:(fun y=>J y a i)=(fun y=>L (fderiv ℝ f y)):=funext (fun y=>actual_spatial_transfer_axis _ a i)
    rw [val]
    intro y _
    exact (L.contDiff.contDiffAt.comp y (fs.contDiffAt.fderiv_right (m:=∞) (by simp))).contDiffWithinAt
  have prod (A B:SpaceModel→SpinRealMatrix)
      (a:∀i j,ContDiffOn ℝ ∞ (fun y=>A y i j) V) (b:∀i j,ContDiffOn ℝ ∞ (fun y=>B y i j) V)
      (i j:Ix3):ContDiffOn ℝ ∞ (fun y=>(A y*B y) i j) V:=by
    simp only [Matrix.mul_apply]
    apply ContDiffOn.sum
    intro k _
    exact (a i k).mul (b k j)
  have trans(B:SpaceModel→SpinRealMatrix) (b:∀i j,ContDiffOn ℝ ∞ (fun y=>B (f y) i j) V) (i j:Ix3):
      ContDiffOn ℝ ∞ (fun y=>((J y).transpose*B (f y)*J y) i j) V:=
    prod _ _ (prod (fun y=>(J y).transpose) (fun y=>B (f y)) (fun a c=>js c a) b) js i j
  have kg(i j:Ix3):ContDiffOn ℝ ∞ (fun y=>k y i j) V:=by
    simp only [eq]
    exact trans h (fun a b y hy=>((hs y hy a b).comp y fs.contDiffAt).contDiffWithinAt) i j
  have sym(y:SpaceModel) (hy:y∈V):(k y).transpose=k y:=by
    rw [eq,transpose_mul,transpose_mul,transpose_transpose,sy y hy,Matrix.mul_assoc]
  have pd(y:SpaceModel) (hy:y∈V):∀v:Tangent,v≠0→0<spinPhysicalQuadratic (k y) v:=by
    rw [eq]
    exact actual_spatial_metric_pull_positive _ _ (isUnit_iff_ne_zero.mpr (jd y hy).ne') (po y hy)
  have det(y:SpaceModel) (hy:y∈V):0<(k y).det:=by
    obtain ⟨gram,cp⟩:=actual_spin_coframe_gram_positive (k y) (fun i j=>congrFun (congrFun (sym y hy) j) i) (pd y hy)
    rw [←gram,Matrix.det_mul,Matrix.det_transpose];exact mul_pos cp cp
  have den:ContDiffOn ℝ ∞ (actualHorizontalChartDensity k) V:=(actualMatrix_det_contDiffOn V k kg).sqrt (fun y hy=>(det y hy).ne')
  have invs:=actualMatrix_inverse_coefficient_contDiffOn V J js (fun y hy=>(jd y hy).ne')
  refine ⟨kg,?_,?_,fun y hy=>⟨sym y hy,det y hy,pd y hy⟩⟩
  · intro i
    change ContDiffOn ℝ ∞ (fun y=>∑j:Ix3,((J y)⁻¹) i j*X (f y) j) V
    apply ContDiffOn.sum
    intro j _
    exact (invs i j).mul (fun y hy=>((xs y hy j).comp y fs.contDiffAt).contDiffWithinAt)
  · intro i
    exact (trans Q (fun a b y hy=>((qs y hy a b).comp y fs.contDiffAt).contDiffWithinAt) _ _).div den
      (fun y hy=>(Real.sqrt_pos.mpr (det y hy)).ne')
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_real_normal_spatial_metric_shift_and_curvature_fields_have_all_true_first_jets_and_positivity_throughout_the_original_positive_coordinate_window_without_any_new_coefficient_assumptions
