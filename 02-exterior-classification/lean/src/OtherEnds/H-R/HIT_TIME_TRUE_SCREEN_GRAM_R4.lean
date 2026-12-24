import TOD6_OTHER_END_PROJECTED_GRAM_PRICE_R2
import Mathlib.Analysis.Calculus.FDeriv.Prod
open Set Filter Function
namespace EMClassification
noncomputable section
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The real hitting-time Fréchet change contributes exactly the
chronological/affine direction and does not change its transverse Gram. -/
theorem other_end_actual_hitting_time_derivative_exact_screen
    (F : ℝ × E → V) (s : E → ℝ) (x : E)
    (hF : DifferentiableAt ℝ F (s x,x)) (hs : DifferentiableAt ℝ s x)
    (u : E) :
    fderiv ℝ (fun y => F (s y,y)) x u =
      fderiv ℝ F (s x,x) (0,u) +
        (fderiv ℝ s x u) • fderiv ℝ F (s x,x) (1,0) := by
  have hds := hs.hasFDerivAt.prodMk (hasFDerivAt_id (𝕜:=ℝ) x)
  have hd := HasFDerivAt.comp x (f := fun y : E => (s y,y)) hF.hasFDerivAt hds
  simp only [Function.comp_def] at hd
  rw [hd.fderiv]
  change fderiv ℝ F (s x,x) (fderiv ℝ s x u,u) = _
  rw [show (fderiv ℝ s x u,u) = (0,u)+(fderiv ℝ s x u) • (1,0) by
    ext <;> simp, map_add,map_smul]

theorem other_end_adding_actual_null_affine_direction_preserves_gram
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    (k u v : V) (hk : B k k = 0) (hu : B k u = 0) (hv : B k v = 0)
    (a b : ℝ) :
    B (u+a • k) (v+b • k) = B u v := by
  have huk := (hB u k).trans hu
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hk,hv,huk,
    mul_zero,add_zero]

theorem other_end_actual_hitting_time_preserves_full_screen_gram
    (F : ℝ × E → V) (s : E → ℝ) (x : E)
    (hF : DifferentiableAt ℝ F (s x,x)) (hs : DifferentiableAt ℝ s x)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    (k : V) (hkRead : fderiv ℝ F (s x,x) (1,0) = k) (hk : B k k = 0)
    (hOrth : ∀ u, B k (fderiv ℝ F (s x,x) (0,u)) = 0) :
    ∀ u v, B (fderiv ℝ (fun y => F (s y,y)) x u) (fderiv ℝ (fun y => F (s y,y)) x v) =
      B (fderiv ℝ F (s x,x) (0,u)) (fderiv ℝ F (s x,x) (0,v)) := by
  intro u v
  rw [other_end_actual_hitting_time_derivative_exact_screen F s x hF hs u,
    other_end_actual_hitting_time_derivative_exact_screen F s x hF hs v,hkRead]
  exact other_end_adding_actual_null_affine_direction_preserves_gram B hB k _ _ hk (hOrth u) (hOrth v) _ _

end
end EMClassification
#print axioms EMClassification.other_end_actual_hitting_time_derivative_exact_screen
#print axioms EMClassification.other_end_adding_actual_null_affine_direction_preserves_gram
#print axioms EMClassification.other_end_actual_hitting_time_preserves_full_screen_gram