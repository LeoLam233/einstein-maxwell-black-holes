import integration_tod3.RestActualAnnularDerivativeLipschitz
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Native Cartesian calculus for the differentiated rest system.
The re-indexed higher fields are actual directional derivatives,
with third-derivative interchange proved in the same smooth germ. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem rest_actual_spatial_direction_derivative
    (u : SpaceModel→ℝ) (x : SpaceModel) (h : ContDiffAt ℝ 2 u x) (a : Ix3) :
    HasFDerivAt (graphDir (endUnitAxis a) u)
      ((ContinuousLinearMap.apply ℝ ℝ (endUnitAxis a)).comp (fderiv ℝ (fderiv ℝ u) x)) x := by
  have H := (h.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ (endUnitAxis a)).hasFDerivAt.comp _ H.hasFDerivAt

theorem rest_actual_graphHessian_symmetric_at
    (u : SpaceModel→ℝ) (x : SpaceModel) (h : ContDiffAt ℝ 2 u x) (a b : Ix3) :
    graphCoreHessian u x a b=graphCoreHessian u x b a := by
  change fderiv ℝ (graphDir (endUnitAxis b) u) x (endUnitAxis a)=
    fderiv ℝ (graphDir (endUnitAxis a) u) x (endUnitAxis b)
  rw [(rest_actual_spatial_direction_derivative u x h b).fderiv,
    (rest_actual_spatial_direction_derivative u x h a).fderiv]
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply] using
    (h.isSymmSndFDerivAt (by norm_num)) (endUnitAxis a) (endUnitAxis b)

theorem rest_actual_axis_ContDiffOn_all
    (U : Set SpaceModel) (hU : IsOpen U) (u : SpaceModel→ℝ) (h : ContDiffOn ℝ ∞ u U) (a : Ix3) :
    ContDiffOn ℝ ∞ (graphDir (endUnitAxis a) u) U :=
  actualGraph_axis_derivative_local_regular U hU a u ∞ (by simpa using h)

theorem rest_actual_graphHessian_differentiates_in_native_order
    (U : Set SpaceModel) (hU : IsOpen U) (u : SpaceModel→ℝ) (h : ContDiffOn ℝ ∞ u U)
    (x : SpaceModel) (hx : x∈U) (a b d : Ix3) :
    graphDir (endUnitAxis d) (fun y=>graphCoreHessian u y a b) x=
      graphCoreHessian (graphDir (endUnitAxis d) u) x a b := by
  let W := graphDir (endUnitAxis b) u
  have hW := ((rest_actual_axis_ContDiffOn_all U hU u h b) x hx).contDiffAt (hU.mem_nhds hx)
  have E : (fun y=>graphCoreHessian u y d b)=ᶠ[𝓝 x](fun y=>graphCoreHessian u y b d) :=
    (hU.eventually_mem hx).mono (fun y hy=>rest_actual_graphHessian_symmetric_at u y
      (((h y hy).contDiffAt (hU.mem_nhds hy)).of_le (by simp)) d b)
  change graphCoreHessian W x d a=_
  rw [rest_actual_graphHessian_symmetric_at W x (hW.of_le (by simp)) d a]
  change fderiv ℝ (fun y=>graphCoreHessian u y d b) x (endUnitAxis a)=
    fderiv ℝ (fun y=>graphCoreHessian u y b d) x (endUnitAxis a)
  rw [E.fderiv_eq]

theorem rest_actual_coordinate_direction_sum
    {I : Type*} [Fintype I] (u : I→SpaceModel→ℝ) (x : SpaceModel)
    (h : ∀ k,DifferentiableAt ℝ (u k) x) (v : SpaceModel) :
    graphDir v (fun y=>∑ k,u k y) x=∑ k,graphDir v (u k) x := by
  unfold graphDir
  simpa only [sum_apply] using congrArg (fun D : SpaceModel→L[ℝ]ℝ=>D v)
    (fderiv_fun_sum (u:=(Finset.univ : Finset I)) (fun i _=>h i))

theorem rest_actual_coordinate_direction_product
    (u w : SpaceModel→ℝ) (x v : SpaceModel)
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    graphDir v (fun y=>u y*w y) x=
      graphDir v u x*w x+u x*graphDir v w x := by
  have H := hu.hasFDerivAt.mul hw.hasFDerivAt
  change HasFDerivAt (fun y=>u y*w y) _ x at H
  unfold graphDir
  rw [H.fderiv,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem rest_actual_state_composition_derivative
    {I : Type*} [Fintype I] (u : I→SpaceModel→ℝ)
    (f : (I→ℝ)→ℝ) (x v : SpaceModel)
    (h : ∀ i,DifferentiableAt ℝ (u i) x) (hf : DifferentiableAt ℝ f (fun i=>u i x)) :
    graphDir v (fun y=>f (fun i=>u i y)) x=
      fderiv ℝ f (fun i=>u i x) (fun i=>graphDir v (u i) x) := by
  let D : SpaceModel→L[ℝ](I→ℝ) := ContinuousLinearMap.pi (fun i=>fderiv ℝ (u i) x)
  have H : HasFDerivAt (fun y i=>u i y) D x :=
    hasFDerivAt_pi.mpr (fun i=>(h i).hasFDerivAt)
  have P := hf.hasFDerivAt.comp x H
  change HasFDerivAt (fun y=>f (fun i=>u i y)) _ x at P
  unfold graphDir
  rw [P.fderiv,ContinuousLinearMap.comp_apply]
  rfl

#print axioms rest_actual_graphHessian_differentiates_in_native_order
#print axioms rest_actual_coordinate_direction_product
#print axioms rest_actual_state_composition_derivative
end
end EMClassification.Tod3.RestHarmonic