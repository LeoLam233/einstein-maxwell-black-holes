import TOD6_OTHER_END_ACTUAL_CUT_BILINEAR_UNIT_PRESSURE_PRICE_R3
import TOD6_OTHER_END_ACTUAL_NATIVE_CUT_INVERSE_ORDINARY_FIRST_PRICE_R3
open Set Filter Function Matrix
open scoped Topology Matrix BigOperators
namespace EMClassification
noncomputable section

/-- The signed scalar is computed from the written cut constraint by dividing
its directional derivative by the positive norm of that same conormal.
This expression makes sense for the smooth continuation of a sheet too. -/
def otherEndWrittenInwardPairing
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (f : SpaceModel → ℝ)
    (U : SpaceModel → SpaceModel) (x : SpaceModel) : ℝ :=
  let d := fun j => fderiv ℝ f x (endUnitAxis j)
  fderiv ℝ f x (U x) / Real.sqrt (∑ i : Ix3, d i * ∑ j : Ix3, I x i j * d j)

theorem other_end_actual_written_normalized_pairing_has_no_scale
    (h I : Matrix Ix3 Ix3 ℝ) (v u : SpaceModel)
    (d : Ix3 → ℝ) (κ a : ℝ) (hκ : 0 < κ)
    (hV : ∀ i : Ix3, ∑ j : Ix3, I i j * d j = κ * v i)
    (hUnit : ∑ i : Ix3, d i * v i = κ)
    (hRead : a = κ * (∑ i : Ix3, ∑ j : Ix3, h i j * u i * v j)) :
    a / Real.sqrt (∑ i : Ix3, d i * ∑ j : Ix3, I i j * d j) =
      ∑ i : Ix3, ∑ j : Ix3, h i j * u i * v j := by
  have hQ : (∑ i : Ix3, d i * ∑ j : Ix3, I i j * d j) = κ^2 := by
    calc
      _ = ∑ i : Ix3, d i * (κ * v i) := by simp only [hV]
      _ = κ * (∑ i : Ix3, d i * v i) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = κ^2 := by rw [hUnit,pow_two]
  rw [hQ,Real.sqrt_sq_eq_abs,abs_of_pos hκ,hRead,mul_comm κ,mul_div_cancel_right₀ _ hκ.ne']

end
end EMClassification
#print axioms EMClassification.other_end_actual_written_normalized_pairing_has_no_scale
