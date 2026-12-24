import TOD2_NORM_KILLING_SCALAR_TRANSPORT_R2
import TOD2_NORM_CURVATURE_FRAME_FINITE_TRANSFER_R4

/-! Scalar budget for the exact symmetric Killing-transport
formula, with the actual Rm contraction isolated from its
subsequent application to the moving-frame derivative. -/
namespace EMClassification
open Set Filter Function
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 630000
set_option maxRecDepth 4050
local notation "F" => SpaceTimeModel

theorem norm_curvature_actual_third_expanded_budget
    (G : Cov2) (x : F) (e : Ix4→F) (V : F) (v : Ix4→ℝ)
    (expand : V=∑k,v k • e k) (A R : ℝ) (A0 : 0≤A)
    (price : ∀k,|v k|≤A)
    (a b d : Ix4) (curv : ∀k,|normLowerCurvature G x (e a) (e b) (e k) (e d)|≤R) :
    |normLowerCurvature G x (e a) (e b) V (e d)|≤4*A*R := by
  let P := (normActualCurvatureOuterPair G x (e d)).comp (normActualCurvatureOnFinal G x (e a) (e b))
  let Q := fun w=>normLowerCurvature G x (e a) (e b) w (e d)
  have eq (w : F) : P w=Q w := by
    simp only [P,LinearMap.comp_apply,normActualCurvatureOnFinal_apply,normActualCurvatureOuterPair_apply,Q]
    rfl
  exact norm_four_slots_actual_linear_read_price P Q eq e v V expand A R A0 price curv

theorem norm_killing_skew_derivative_scalar_budget
    (der r₀ r₁ r₂ X Y A U R S : ℝ)
    (derivRead : der=(r₀-r₁+r₂)/2+X+Y)
    (H₀ : |r₀|≤4*U*R) (H₁ : |r₁|≤4*U*R) (H₂ : |r₂|≤4*U*R)
    (B₁ : |X|≤4*A*S) (B₂ : |Y|≤4*A*S) :
    |der|≤6*U*R+8*A*S := by
  have z : |(r₀-r₁+r₂)/2|≤6*U*R := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [H₀,H₁,H₂,abs_sub r₀ r₁,abs_add_le (r₀-r₁) r₂]
  rw [derivRead]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add z B₁) B₂).trans_eq (by ring))

end
end EMClassification
#print axioms EMClassification.norm_curvature_actual_third_expanded_budget
#print axioms EMClassification.norm_killing_skew_derivative_scalar_budget

