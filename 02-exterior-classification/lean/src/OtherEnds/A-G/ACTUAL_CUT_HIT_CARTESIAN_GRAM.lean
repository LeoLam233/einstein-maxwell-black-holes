import TOD6_OTHER_END_HIT_TIME_TRUE_SCREEN_GRAM_R4
import Mathlib.Analysis.Calculus.FDeriv.Prod
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Evaluate the original ray-bundle Gram at its original cut
intersection, using the very same physical end writing j. -/
theorem other_end_actual_cut_hit_has_same_Cartesian_gram
    (P : ℝ × E → V) (τ : E → ℝ) (J : X → V) (x : E) (Xcoord : E → X)
    (hP : DifferentiableAt ℝ P (τ x,x)) (hτ : DifferentiableAt ℝ τ x)
    (hJ : DifferentiableAt ℝ J (Xcoord x)) (hX : DifferentiableAt ℝ Xcoord x)
    (hWrite : (fun y => P (τ y,y)) =ᶠ[𝓝 x] J ∘ Xcoord)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hSym : ∀ a b, B a b = B b a)
    (k : V) (hK : fderiv ℝ P (τ x,x) (1,0) = k) (hN : B k k = 0)
    (u v : E) (hu : B k (fderiv ℝ P (τ x,x) (0,u)) = 0)
    (hv : B k (fderiv ℝ P (τ x,x) (0,v)) = 0) :
    B (fderiv ℝ J (Xcoord x) (fderiv ℝ Xcoord x u))
      (fderiv ℝ J (Xcoord x) (fderiv ℝ Xcoord x v)) =
    B (fderiv ℝ P (τ x,x) (0,u)) (fderiv ℝ P (τ x,x) (0,v)) := by
  have hj := hJ.hasFDerivAt.comp x hX.hasFDerivAt
  have hRead (w : E) :
      fderiv ℝ (fun y => P (τ y,y)) x w =
        fderiv ℝ J (Xcoord x) (fderiv ℝ Xcoord x w) := by
    rw [hWrite.fderiv_eq,hj.fderiv]
    rfl
  rw [←hRead u,←hRead v]
  rw [other_end_actual_hitting_time_derivative_exact_screen P τ x hP hτ u,
    other_end_actual_hitting_time_derivative_exact_screen P τ x hP hτ v,hK]
  exact other_end_adding_actual_null_affine_direction_preserves_gram B hSym k _ _
    hN hu hv _ _

end
end EMClassification
#print axioms EMClassification.other_end_actual_cut_hit_has_same_Cartesian_gram