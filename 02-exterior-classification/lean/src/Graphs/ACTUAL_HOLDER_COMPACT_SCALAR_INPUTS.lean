import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A compactly supported smooth scalar extension supplies all the
global one-variable estimates needed by the two-point Hölder
implicit derivative, through its genuine iterated derivatives. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology ContDiff
noncomputable section

def actualFillingScalarD (F : ℝ→ℝ) (x : ℝ) : ℝ := fderiv ℝ F x 1

theorem actualFilling_scalar_derivative_same
    (F : ℝ→ℝ) (C : ContDiff ℝ ∞ F) (S : HasCompactSupport F) :
    ContDiff ℝ ∞ (actualFillingScalarD F) ∧ HasCompactSupport (actualFillingScalarD F) ∧
      (∀ x,HasDerivAt F (actualFillingScalarD F x) x) := by
  refine ⟨(C.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const,S.fderiv_apply ℝ 1,?_⟩
  intro x
  exact (C.differentiable (by simp) x).hasFDerivAt.hasDerivAt

theorem actualFilling_scalar_bounded_on_true_support
    (F : ℝ→ℝ) (C : Continuous F) (S : HasCompactSupport F) :
    ∃ K≥0,∀ x,|F x|≤K := by
  obtain ⟨C₀,hC⟩ := S.exists_bound_of_continuousOn C.continuousOn
  refine ⟨max C₀ 0,le_max_right _ _,?_⟩
  intro x
  by_cases h : x∈tsupport F
  · simpa only [Real.norm_eq_abs] using (hC x h).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport h,abs_zero]
    exact le_max_right _ _

theorem actualFilling_scalar_lipschitz_from_true_derivative
    (F : ℝ→ℝ) (C : Differentiable ℝ F) (K : ℝ) (K₀ : 0≤K)
    (D : ∀ x,|actualFillingScalarD F x|≤K) :
    ∀ x y,|F x-F y|≤K*|x-y| := by
  have B (x : ℝ) (_ : x∈univ) : ‖fderiv ℝ F x‖≤K := by
    apply ContinuousLinearMap.opNorm_le_bound _ K₀
    intro z
    have E : (fderiv ℝ F x) z=z • actualFillingScalarD F x := by
      conv_lhs => rw [show z=z • (1:ℝ) by simp]
      rw [map_smul]
      rfl
    rw [E,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (D x) (abs_nonneg _)).trans_eq (mul_comm _ _)
  intro x y
  have P := Convex.norm_image_sub_le_of_norm_fderiv_le (fun w _=>C w) B
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using P

theorem actualFilling_compact_smooth_scalar_strict_inputs
    (F : ℝ→ℝ) (FC : ContDiff ℝ ∞ F) (FS : HasCompactSupport F) :
    let g := actualFillingScalarD F
    let g' := actualFillingScalarD g
    ∃ K≥0,∃ M≥0,∃ L≥0,
      (∀ t,HasDerivAt F (g t) t) ∧ (∀ t,HasDerivAt g (g' t) t) ∧
      Continuous g ∧ Continuous g' ∧
      (∀ a b,|F a-F b|≤K*|a-b|) ∧ (∀ a b,|g a-g b|≤M*|a-b|) ∧
      (∀ t,|g' t|≤M) ∧ (∀ a b,|g' a-g' b|≤L*|a-b|) := by
  intro g g'
  obtain ⟨gC,gS,DF⟩ := actualFilling_scalar_derivative_same F FC FS
  obtain ⟨g'C,g'S,Dg⟩ := actualFilling_scalar_derivative_same g gC gS
  obtain ⟨ggC,ggS,_⟩ := actualFilling_scalar_derivative_same g' g'C g'S
  obtain ⟨K,K₀,Kg⟩ := actualFilling_scalar_bounded_on_true_support g gC.continuous gS
  obtain ⟨M,M₀,Mg⟩ := actualFilling_scalar_bounded_on_true_support g' g'C.continuous g'S
  obtain ⟨L,L₀,Lg⟩ := actualFilling_scalar_bounded_on_true_support _ ggC.continuous ggS
  exact ⟨K,K₀,M,M₀,L,L₀,DF,Dg,gC.continuous,g'C.continuous,
    actualFilling_scalar_lipschitz_from_true_derivative F (FC.differentiable (by simp)) K K₀ Kg,
    actualFilling_scalar_lipschitz_from_true_derivative g (gC.differentiable (by simp)) M M₀ Mg,
    Mg,actualFilling_scalar_lipschitz_from_true_derivative g' (g'C.differentiable (by simp)) L L₀ Lg⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_scalar_derivative_same
#print axioms EMClassification.Tod4.actualFilling_scalar_lipschitz_from_true_derivative
#print axioms EMClassification.Tod4.actualFilling_compact_smooth_scalar_strict_inputs
