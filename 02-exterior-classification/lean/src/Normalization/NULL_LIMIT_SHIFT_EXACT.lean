import TOD2_NORM_NULL_LIMIT_SPATIAL_ALIGNMENT_R2

/-! At a nonzero null future limit use one fixed Householder
rotation and one positive time normalization. The limiting
pulled-back shift is the literal third spatial Cartesian row. -/
namespace EMClassification
open Set Filter Function
open scoped BigOperators
noncomputable section
set_option maxRecDepth 3820
set_option maxHeartbeats 950000
local notation "E" => SpaceModel

theorem norm_original_true_null_shift_alignment
    (z : Ix4→ℝ) (future : z 0<0)
    (isNull : (∑i:Ix3,(z i.succ)^2)=(z 0)^2) :
    let a := -z 0
    let B : E := WithLp.toLp 2 (fun i:Ix3=>z i.succ)
    0<a ∧ ∃Q:E→L[ℝ]E,
      Function.Involutive Q ∧
      (∀x y,inner ℝ (Q x) (Q y)=inner ℝ x y) ∧
      (∀x,inner ℝ B (Q x)=a*inner ℝ (endUnitAxis (2:Ix3)) x) := by
  intro a B
  have a0 : 0<a := neg_pos.mpr future
  have sq : ‖B‖^2=a^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑i:Ix3,(z i.succ)^2)=(-z 0)^2
    rw [neg_sq]
    exact isNull
  have bn : ‖B‖=a := le_antisymm
    (le_of_sq_le_sq (le_of_eq sq) a0.le)
    (le_of_sq_le_sq (le_of_eq sq.symm) (norm_nonneg _))
  let b := a⁻¹ • B
  have ub : ‖b‖=1 := by
    dsimp [b]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr a0),bn]
    exact inv_mul_cancel₀ a0.ne'
  obtain ⟨Q,hQ,O,I⟩ := norm_end_fixed_unit_spatial_alignment b (endUnitAxis (2:Ix3)) ub
    (norm_original_end_axis_unit 2)
  have eq : a • b=B := by dsimp [b];rw [smul_smul,mul_inv_cancel₀ a0.ne',one_smul]
  have QB : Q B=a • endUnitAxis (2:Ix3) := by rw [←eq,map_smul,hQ]
  refine ⟨a0,Q,I,O,fun x=>?_⟩
  have h := O B (Q x)
  rw [I x,QB,real_inner_smul_left] at h
  exact h.symm

end
end EMClassification
#print axioms EMClassification.norm_original_true_null_shift_alignment

