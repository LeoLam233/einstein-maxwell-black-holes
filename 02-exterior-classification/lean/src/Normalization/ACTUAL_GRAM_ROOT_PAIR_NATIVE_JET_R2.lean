import TOD2_NORM_TRANSVERSE_GRAM_SMOOTH_JETS_R3
import Mathlib.Analysis.Calculus.MeanValue

/-! On one fixed cube of physical Gram coefficients, the
positive root and its inverse share uniform value and
operator-word derivative prices. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4430
set_option maxHeartbeats 2600000

theorem norm_actual_Gram_pair_joint_native_price :
    ∃K>0,
      (∀a b:NormGramCoordinates,a∈normGramCube→b∈normGramCube→∀i j:Fin 2,
        |normGramPositiveRootAt a i j-normGramPositiveRootAt b i j|≤K*‖a-b‖ ∧
        |normGramPositiveInverseRootAt a i j-normGramPositiveInverseRootAt b i j|≤K*‖a-b‖) ∧
      (∀{E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (u:E→NormGramCoordinates) (x v:E),DifferentiableAt ℝ u x→u x∈normGramCube→
        ∀i j:Fin 2,
        |fderiv ℝ (fun y=>normGramPositiveRootAt (u y) i j) x v|≤K*‖fderiv ℝ u x v‖ ∧
        |fderiv ℝ (fun y=>normGramPositiveInverseRootAt (u y) i j) x v|≤K*‖fderiv ℝ u x v‖) := by
  obtain ⟨K,k0,J⟩ := norm_gram_cube_uniform_actual_derivatives
  have reg (a:NormGramCoordinates) (ha:a∈normGramCube) (i j:Fin 2) :
      DifferentiableAt ℝ (fun y=>normGramPositiveRootAt y i j) a ∧
      DifferentiableAt ℝ (fun y=>normGramPositiveInverseRootAt y i j) a := by
    obtain ⟨l,m,n⟩ := norm_gram_cube_component_box a ha
    have P := norm_transverse_gram_inverse_root_uniform_close a.1 a.2.1 a.2.2 (1/8)
      (by norm_num) le_rfl l m n
    have R := norm_gram_root_pair_CTop a P.1 P.2.1 P.2.2.1 i j
    exact ⟨R.1.differentiableAt (by simp),R.2.differentiableAt (by simp)⟩
  have cube : Convex ℝ normGramCube := convex_closedBall _ _
  refine ⟨K,k0,?_,?_⟩
  · intro a b ha hb i j
    refine ⟨?_,?_⟩
    · rw [←Real.norm_eq_abs]
      exact Convex.norm_image_sub_le_of_norm_fderiv_le
        (f:=fun y=>normGramPositiveRootAt y i j)
        (fun z hz=>(reg z hz i j).1) (fun z hz=>(J z hz i j).1) cube hb ha
    · rw [←Real.norm_eq_abs]
      exact Convex.norm_image_sub_le_of_norm_fderiv_le
        (f:=fun y=>normGramPositiveInverseRootAt y i j)
        (fun z hz=>(reg z hz i j).2) (fun z hz=>(J z hz i j).2) cube hb ha
  · intro E _ _ u x v du hx i j
    have H (f:NormGramCoordinates→ℝ) (df:DifferentiableAt ℝ f (u x)) (dfK:‖fderiv ℝ f (u x)‖≤K) :
        |fderiv ℝ (fun y=>f (u y)) x v|≤K*‖fderiv ℝ u x v‖ := by
      have d := (df.hasFDerivAt.comp x du.hasFDerivAt).fderiv
      change |fderiv ℝ (f ∘ u) x v|≤_
      rw [d,←Real.norm_eq_abs]
      exact ((fderiv ℝ f (u x)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right dfK (norm_nonneg _))
    exact ⟨H _ (reg _ hx i j).1 (J _ hx i j).1,H _ (reg _ hx i j).2 (J _ hx i j).2⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_Gram_pair_joint_native_price
