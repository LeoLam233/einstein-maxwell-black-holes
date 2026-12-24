import TOD2_NORM_KID_ZERO_SKEW_RELATIVE_PHYSICAL_RATES
import Mathlib.Analysis.ODE.Gronwall

/-! After the actual common skew limit has vanished, the relative
derivative bound propagates a real zero through any small ball inside
the original end. This does not require a timelike original T. -/
namespace EMClassification
open Set Filter Function Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem actual_relative_KID_zero_propagates_inside_same_ball
    (W:E→F) (x y:E) (δ C:ℝ) (Y:y∈ball x δ) (X:W x=0)
    (Reg:∀z∈ball x δ,DifferentiableAt ℝ W z ∧ ‖fderiv ℝ W z‖≤C*‖W z‖) :
    W y=0 := by
  let u:=y-x
  let c:=fun t:ℝ=>x+t • u
  have Dc (t:ℝ) : HasDerivAt c u t := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id t).smul_const u).const_add x)
  have c0 : c 0=x := by simp [c]
  have c1 : c 1=y := by simp only [c,u,one_smul];abel
  have r : ‖u‖<δ := by
    rw [mem_ball,dist_eq_norm] at Y
    exact Y
  have room (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : c t∈ball x δ := by
    rw [mem_ball,dist_eq_norm]
    have E : c t-x=t • u := by dsimp [c];abel
    rw [E,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg u) ht.2).trans_lt r
  let V:=W∘c
  let D:=fun t=>fderiv ℝ W (c t) u
  have jet (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : HasDerivAt V (D t) t :=
    (Reg (c t) (room t ht)).1.hasFDerivAt.comp_hasDerivAt t (Dc t)
  have cont : ContinuousOn V (Icc (0:ℝ) 1) :=
    fun t ht=>(jet t ht).continuousAt.continuousWithinAt
  have cost (t:ℝ) (ht:t∈Ico (0:ℝ) 1) : ‖D t‖≤(C*‖u‖)*‖V t‖ := by
    have H := (Reg (c t) (room t ⟨ht.1,ht.2.le⟩)).2
    change ‖fderiv ℝ W (c t) u‖≤(C*‖u‖)*‖W (c t)‖
    calc
      _≤‖fderiv ℝ W (c t)‖*‖u‖ := (fderiv ℝ W (c t)).le_opNorm u
      _≤(C*‖W (c t)‖)*‖u‖ := mul_le_mul_of_nonneg_right H (norm_nonneg u)
      _=_ := by ring
  have z : V 0=0 := by change W (c 0)=0;rw [c0,X]
  have h := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right cont
    (fun t ht=>(jet t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) z cost 1 ⟨zero_le_one,le_rfl⟩
  change W (c 1)=0 at h
  rwa [c1] at h

end
end EMClassification
#print axioms EMClassification.actual_relative_KID_zero_propagates_inside_same_ball
