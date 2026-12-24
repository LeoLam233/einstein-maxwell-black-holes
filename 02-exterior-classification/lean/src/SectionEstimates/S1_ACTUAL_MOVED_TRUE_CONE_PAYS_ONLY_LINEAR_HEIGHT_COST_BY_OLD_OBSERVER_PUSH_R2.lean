import TOD2_WEDGE_ACTUAL_HEIGHT_SINH_DEFORMATION_R3
import TOD4_TOD5_S1_ACTUAL_RETAINED_LORENTZ_FRAME_COMPARES_TRUE_ORIGINAL_CONES_R3

open Set Filter Function Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the same actual native box, changing the graph height by d
can violate the old squared cone inequality by only C*d. A
controlled positive push along the old strict observer makes the
new unit vector old-causal, without losing half of its size. This
accounts for the genuine cone-motion loss in the sinh deformation. -/
theorem actualS1_moved_unit_causal_vector_has_one_nearby_old_future_causal_vector
    (g : E→L[ℝ]E→L[ℝ]ℝ) (u W : E) (d C κ L0s : ℝ)
    (d0 : 0≤d) (k0 : 0<κ) (L0 : 0≤L0s) (coef : C≤2*L0s*κ)
    (oldLoss : g u u≤C*d) (time : g W W≤0) (sym : g W u=g u W)
    (cross : g u W≤-κ) (unit : ‖u‖=1) (small : L0s*d*‖W‖≤1/2) :
    let v := u+(L0s*d)•W
    g v v≤0 ∧ g v W<0 ∧ (1/2:ℝ)≤‖v‖ := by
  intro v
  let t := L0s*d
  have t0 : 0≤t := mul_nonneg L0 d0
  have ex : g v v=g u u+2*t*g u W+t^2*g W W := by
    change g (u+t•W) (u+t•W)=_
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,sym]
    ring
  have e₁ : 2*t*g u W≤2*t*(-κ) := mul_le_mul_of_nonneg_left cross (mul_nonneg (by norm_num) t0)
  have e₂ : t^2*g W W≤0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) time
  have e₃ : C*d≤2*L0s*κ*d := mul_le_mul_of_nonneg_right coef d0
  refine ⟨?_,?_,?_⟩
  · rw [ex]
    dsimp [t] at e₁ e₂
    nlinarith only [oldLoss,e₁,e₂,e₃]
  · change g (u+t•W) W<0
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    exact add_lt_of_lt_of_nonpos (cross.trans_lt (neg_lt_zero.mpr k0))
      (mul_nonpos_of_nonneg_of_nonpos t0 time)
  · have A : ‖u‖≤‖v‖+‖t•W‖ := by
      have B : v-t•W=u := add_sub_cancel_right u (t•W)
      rw [←B]
      exact norm_sub_le v (t•W)
    rw [unit,norm_smul,Real.norm_eq_abs,abs_of_nonneg t0] at A
    exact by linarith only [A,show t*‖W‖≤1/2 from small]

/-- Transfer a true old causal conormal lower bound to the moved
actual cone. The price is linear in the same height displacement;
a fixed original radial/observer choice is enough for all nearby
points once the compact metric and conormal bounds are available. -/
theorem actualS1_moved_original_cone_loses_at_most_old_observer_conormal_times_height
    (g : E→L[ℝ]E→L[ℝ]ℝ) (u W : E) (L : E→L[ℝ]ℝ) (d C κ L0s m D : ℝ)
    (d0 : 0≤d) (k0 : 0<κ) (L0 : 0≤L0s) (coef : C≤2*L0s*κ) (m0 : 0≤m)
    (oldLoss : g u u≤C*d) (time : g W W≤0) (sym : g W u=g u W)
    (cross : g u W≤-κ) (unit : ‖u‖=1) (small : L0s*d*‖W‖≤1/2)
    (dual : ∀ v : E,g v v≤0→g v W<0→m*‖v‖≤L v)
    (size : L W≤D) :
    (m/2-L0s*D*d)≤L u := by
  let v := u+(L0s*d)•W
  obtain ⟨C₀,C₁,V⟩ := actualS1_moved_unit_causal_vector_has_one_nearby_old_future_causal_vector
    g u W d C κ L0s d0 k0 L0 coef oldLoss time sym cross unit small
  have B : m*‖v‖≤L v := dual v C₀ C₁
  have B' : m/2≤m*‖v‖ := by
    calc
      _=m*(1/2:ℝ) := by ring
      _≤m*‖v‖ := mul_le_mul_of_nonneg_left V m0
  have L' : L v=L u+L0s*d*L W := by
    change L (u+(L0s*d)•W)=_
    rw [map_add,map_smul,smul_eq_mul]
  have price : (L0s*d)*L W≤(L0s*d)*D := mul_le_mul_of_nonneg_left size (mul_nonneg L0 d0)
  rw [L'] at B
  nlinarith only [B,B',price]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_moved_unit_causal_vector_has_one_nearby_old_future_causal_vector
#print axioms EMClassification.Tod4.actualS1_moved_original_cone_loses_at_most_old_observer_conormal_times_height
