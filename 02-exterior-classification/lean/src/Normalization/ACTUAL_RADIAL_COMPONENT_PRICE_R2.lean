import TOD2_NORM_AFFALLOFF_ACTUAL_WORDS_R2
import TOD2_NORM_RADIAL_SECANT_LIMIT_R2

/-! Take the actual derivative on any original end ray from the
three strictly ordinary coordinate rows. These statements apply
to the global scalar T and ∇T components, with one constant
before an arbitrary direction is fixed. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 2300000
local notation "E" => SpaceModel

theorem norm_original_linear_direction_price (u : E) (L : E→L[ℝ]ℝ) (A : ℝ) (_A0 : 0≤A)
    (P : ∀i,|L (endUnitAxis i)|≤A) :
    |L u|≤3*A*‖u‖ := by
  calc
    _ = |∑i,u i*L (endUnitAxis i)| := by
      conv_lhs => rw [←sum_smul_endUnitAxis u]
      simp only [map_sum,map_smul,smul_eq_mul]
    _ ≤ ∑i,|u i*L (endUnitAxis i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_i:Ix3,‖u‖*A := Finset.sum_le_sum (fun i _=>by
      rw [abs_mul]
      have U : |u i|≤‖u‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
      exact mul_le_mul U (P i) (abs_nonneg _) (norm_nonneg _))
    _ = _ := by simp;ring

theorem norm_original_radial_germ_has_same_physical_derivative
    (V : E→ℝ) (u : E) (r : ℝ) (reg : DifferentiableAt ℝ V (r • u)) :
    HasDerivAt (fun s:ℝ=>V (s • u)) (fderiv ℝ V (r • u) u) r := by
  have s := (hasDerivAt_id' r).smul_const u
  rw [one_smul] at s
  exact reg.hasFDerivAt.comp_hasDerivAt r s

theorem norm_original_radial_derivative_pays_all_directions
    (V : E→ℝ) (u : E) (r A : ℝ) (A0 : 0≤A) (unit : ‖u‖=1)
    (reg : DifferentiableAt ℝ V (r • u))
    (P : ∀i,|fderiv ℝ V (r • u) (endUnitAxis i)|≤A) :
    let g := fun s:ℝ=>V (s • u)
    HasDerivAt g (deriv g r) r ∧ |deriv g r|≤3*A := by
  intro g
  have v := norm_original_radial_germ_has_same_physical_derivative V u r reg
  have D : deriv g r=fderiv ℝ V (r • u) u := v.deriv
  refine ⟨D.symm ▸ v,?_⟩
  rw [D]
  simpa only [unit,mul_one] using norm_original_linear_direction_price u (fderiv ℝ V (r • u)) A A0 P

end
end EMClassification
#print axioms EMClassification.norm_original_linear_direction_price
#print axioms EMClassification.norm_original_radial_derivative_pays_all_directions
