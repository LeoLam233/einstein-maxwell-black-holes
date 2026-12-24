import TOD4_S1_ACTUAL_HALFSPACE_INWARD_MOLLIFIER_CONORMAL_R2
import TOD6_HORIZON_SCALED_MOLLIFICATION_UNIFORM_VALUE_R4

/-! The same inward convolution used for the actual conormal
inherits the uniform value price needed in the finite partition.
This does not change kernels or extend the graph to the wrong side. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

theorem actualS1_same_inward_mollifier_uniform_height_error
    (u κ : SpaceModel→ℝ) (k : Ix3) (ε : ℝ) (ε0 : 0≤ε)
    (x : SpaceModel) {L : NNReal} (Lip : LipschitzWith L u)
    (K : Continuous κ) (compact : HasCompactSupport κ)
    (pos : ∀ y,0≤κ y) (mass : (∫ y : SpaceModel,κ y)=1)
    (support : ∀ y,ε<‖y‖→κ y=0) :
    |actualS1InwardMollifiedHeight u κ k ε x-u x|≤
      (L:ℝ)*(2*ε*‖endUnitAxis k‖+ε) := by
  let z := actualS1InwardCenter k ε x
  let D := fun y : SpaceModel=>κ y*(u (z-y)-u x)
  let C := (L:ℝ)*(2*ε*‖endUnitAxis k‖+ε)
  have Iκ : Integrable κ := K.integrable_of_hasCompactSupport compact
  have Iz : Integrable (fun y : SpaceModel=>κ y*u (z-y)) := by
    have A := horizonScaledMollification_integrable_section u κ Lip.continuous compact K 1 z
    simpa only [one_smul,mul_comm] using A
  have Ix : Integrable (fun y : SpaceModel=>u x*κ y) := Iκ.const_mul _
  have ID : Integrable D := by
    convert Iz.sub Ix using 1
    funext y
    change κ y*(u (z-y)-u x)=κ y*u (z-y)-u x*κ y
    ring
  have E : (∫ y,D y)=actualS1InwardMollifiedHeight u κ k ε x-u x := by
    unfold D
    simp only [mul_sub]
    rw [integral_sub Iz (Iκ.mul_const _),integral_mul_const,mass,one_mul]
    rfl
  have pt (y : SpaceModel) : |D y|≤C*κ y := by
    by_cases Y : ε < ‖y‖
    · simp [D,support y Y]
    · have N : ‖z-y-x‖≤2*ε*‖endUnitAxis k‖+ε := by
        have A : z-y-x=(2*ε) • endUnitAxis k-y := by
          dsimp [z,actualS1InwardCenter]
          abel
        rw [A]
        apply (norm_sub_le _ _).trans
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤2*ε)]
        exact add_le_add le_rfl (le_of_not_gt Y)
      have W := Lip.dist_le_mul (z-y) x
      rw [Real.dist_eq,dist_eq_norm] at W
      have B := W.trans (mul_le_mul_of_nonneg_left N L.property)
      rw [show D y=κ y*(u (z-y)-u x) from rfl,abs_mul,abs_of_nonneg (pos y),mul_comm C]
      exact mul_le_mul_of_nonneg_left B (pos y)
  rw [←E]
  calc
    _ ≤ ∫ y,|D y| := abs_integral_le_integral_abs
    _ ≤ ∫ y,C*κ y := integral_mono ID.abs (Iκ.const_mul _) pt
    _ = C := by rw [integral_const_mul,mass,mul_one]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualS1_same_inward_mollifier_uniform_height_error
