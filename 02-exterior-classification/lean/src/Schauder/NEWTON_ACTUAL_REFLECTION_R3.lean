import TOD4_SCHAUDER_NEWTON_ACTUAL_HESSIAN_R5
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The spatial Haar symmetries needed for the actual annular
Newton-Hessian cancellation. All maps are genuine isometries of
the real chart, not changes of independent variables in a formal sum. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology BigOperators
noncomputable section

def graphSignedPermLinear (σ : Equiv.Perm Ix3) (e : Ix3→ℝ)
    (he : ∀ i,e i^2=1) : SpaceModel ≃ₗ[ℝ] SpaceModel where
  toFun x := WithLp.toLp 2 (fun i=>e i*x (σ i))
  invFun x := WithLp.toLp 2 (fun j=>e (σ.symm j)*x (σ.symm j))
  left_inv x := by
    apply PiLp.ext
    intro j
    change e (σ.symm j)*(e (σ.symm j)*x (σ (σ.symm j)))=x j
    rw [σ.apply_symm_apply,←mul_assoc,←pow_two,he,one_mul]
  right_inv x := by
    apply PiLp.ext
    intro i
    change e i*(e (σ.symm (σ i))*x (σ.symm (σ i)))=x i
    rw [σ.symm_apply_apply,←mul_assoc,←pow_two,he,one_mul]
  map_add' x y := by
    apply PiLp.ext
    intro i
    change e i*(x (σ i)+y (σ i))=e i*x (σ i)+e i*y (σ i)
    ring
  map_smul' r x := by
    apply PiLp.ext
    intro i
    change e i*(r*x (σ i))=r*(e i*x (σ i))
    ring

def graphSignedPermIsometry (σ : Equiv.Perm Ix3) (e : Ix3→ℝ)
    (he : ∀ i,e i^2=1) : SpaceModel ≃ₗᵢ[ℝ] SpaceModel where
  toLinearEquiv := graphSignedPermLinear σ e he
  norm_map' x := by
    have h : ‖graphSignedPermLinear σ e he x‖^2=‖x‖^2 := by
      simp only [EuclideanSpace.real_norm_sq_eq]
      change (∑ i : Ix3,(e i*x (σ i))^2)=∑ i : Ix3,(x i)^2
      simp only [mul_pow,he,one_mul]
      exact Equiv.sum_comp σ (fun i=>(x i)^2)
    have hs := congrArg Real.sqrt h
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hs

theorem graphSignedPermIsometry_slot (σ : Equiv.Perm Ix3) (e : Ix3→ℝ)
    (he : ∀ i,e i^2=1) (x : SpaceModel) (i : Ix3) :
    graphSignedPermIsometry σ e he x i=e i*x (σ i) := rfl

theorem graphSignedPerm_hessian (σ : Equiv.Perm Ix3) (e : Ix3→ℝ)
    (he : ∀ i,e i^2=1) (x : SpaceModel) (i j : Ix3) :
    graphNewtonHessian (graphSignedPermIsometry σ e he x) i j =
      (e i*e j)*graphNewtonHessian x (σ i) (σ j) := by
  have hn : graphNewtonQ (graphSignedPermIsometry σ e he x)=graphNewtonQ x := by
    simp only [graphNewtonQ_norm,LinearIsometryEquiv.norm_map]
  unfold graphNewtonHessian
  rw [hn,graphSignedPermIsometry_slot,graphSignedPermIsometry_slot]
  by_cases h : i=j
  · subst j
    have hE : e i*e i=1 := by rw [←pow_two,he]
    have hV : 3*graphNewtonQ x^(-(5/2):ℝ)*(e i*x (σ i))*(e i*x (σ i)) =
        3*graphNewtonQ x^(-(5/2):ℝ)*x (σ i)*x (σ i) := by
      calc
        _ = (e i*e i)*(3*graphNewtonQ x^(-(5/2):ℝ)*x (σ i)*x (σ i)) := by ring
        _ = _ := by rw [hE,one_mul]
    simp only [ite_true,mul_one,hE,hV,one_mul]
  · simp only [h,σ.injective.ne h,ite_false,mul_zero,zero_sub]
    ring

theorem actualNewton_radialIntegral_perm
    (σ : Equiv.Perm Ix3) (e : Ix3→ℝ) (he : ∀ i,e i^2=1)
    (a b : ℝ) (f : SpaceModel→ℝ) :
    (∫ x in {y : SpaceModel | a≤‖y‖ ∧ ‖y‖≤b},f (graphSignedPermIsometry σ e he x)) =
      ∫ x in {y : SpaceModel | a≤‖y‖ ∧ ‖y‖≤b},f x := by
  let K := {y : SpaceModel | a≤‖y‖ ∧ ‖y‖≤b}
  let L := graphSignedPermIsometry σ e he
  have hK : MeasurableSet K :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hEq : K.indicator (f ∘ L)=K.indicator f ∘ L := by
    funext x
    have hL : L x∈K ↔ x∈K := by simp only [K,mem_ofPred_eq,L.norm_map]
    change K.indicator (f ∘ L) x=K.indicator f (L x)
    by_cases hx : x∈K
    · simp only [indicator_of_mem hx,indicator_of_mem (hL.mpr hx),Function.comp_apply]
    · simp only [indicator_of_notMem hx,indicator_of_notMem (fun k=>hx (hL.mp k))]
  have hMP := L.measurePreserving
  change (∫ x in K,(f ∘ L) x)=∫ x in K,f x
  rw [←integral_indicator hK,←integral_indicator hK,hEq]
  exact hMP.integral_comp L.toHomeomorph.measurableEmbedding _

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphSignedPermIsometry_slot
#print axioms EMClassification.Tod4.graphSignedPerm_hessian
#print axioms EMClassification.Tod4.actualNewton_radialIntegral_perm