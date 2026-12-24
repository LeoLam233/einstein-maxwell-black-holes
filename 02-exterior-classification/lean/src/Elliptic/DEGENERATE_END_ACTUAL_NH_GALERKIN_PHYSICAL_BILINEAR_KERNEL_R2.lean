import TOD4_DEGENERATE_END_ACTUAL_NH_GALERKIN_ZERO_ROW_R3
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The finite weak approximation itself: G maps a smooth trial
function to its actual differential and J to multiplication by
the same physical one-form. A constant annihilates the test
row. The estimate is for the norm of Gv, not a model norm. -/
namespace EMClassification.Tod4
open Set Filter Function
noncomputable section
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem actualNH_finite_Galerkin_bilinear_same_weak_kernel
    (G J : E→ₗ[ℝ]H) (c : E) (c₀ : c≠0) (Gc : G c=0) (C : ℝ) (C₀ : 0≤C)
    (h : ∀ v,‖J v‖≤C*‖v‖) :
    ∃ v : E,‖v‖=1 ∧ ‖G v‖≤C ∧ ∀ w : E,inner ℝ (G v+J v) (G w)=0 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let g : E→L[ℝ]H := G.toContinuousLinearMap
  let b (u : E) : E→L[ℝ]ℝ := (innerSL ℝ (G u+J u)).comp g
  have bR (u v : E) : b u v=inner ℝ (G u+J u) (G v) := by
    change innerSL ℝ (G u+J u) (G v)=_
    rw [innerSL_apply_apply]
  let R := (InnerProductSpace.toDual ℝ E).symm
  let L : E→ₗ[ℝ]E :=
    { toFun := fun u=>R (b u)
      map_add' := by
        intro u v
        have E : b (u+v)=b u+b v := by
          ext w
          rw [_root_.add_apply,bR,bR,bR,map_add,map_add]
          rw [show G u+G v+(J u+J v)=(G u+J u)+(G v+J v) by abel,inner_add_left]
        rw [E,map_add]
      map_smul' := by
        intro t u
        have E : b (t • u)=t • b u := by
          ext w
          rw [_root_.smul_apply,bR,bR,map_smul,map_smul,←smul_add,real_inner_smul_left]
          rfl
        rw [RingHom.id_apply,E,map_smul] }
  have Lr (u v : E) : inner ℝ (L u) v=inner ℝ (G u+J u) (G v) :=
    calc
      inner ℝ (L u) v=b u v := InnerProductSpace.toDual_symm_apply
      _=inner ℝ (G u+J u) (G v) := bR u v
  let obs : E→ₗ[ℝ]ℝ := (innerSL ℝ c).toLinearMap
  have cc : obs c≠0 := by
    change innerSL ℝ c c≠0
    rw [innerSL_apply_apply,real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr c₀)
  have zero (v : E) : obs (L v)=0 := by
    change innerSL ℝ c (L v)=0
    rw [innerSL_apply_apply,real_inner_comm,Lr,Gc,inner_zero_right]
  obtain ⟨v,vN,vL⟩ := actualNH_Galerkin_nontrivial_unit_kernel_from_real_constant_test L obs c cc zero
  have P (w : E) : inner ℝ (G v+J v) (G w)=0 := by rw [←Lr,vL,inner_zero_left]
  have p : ‖G v‖^2+inner ℝ (J v) (G v)=0 := by
    simpa only [inner_add_left,real_inner_self_eq_norm_sq] using P v
  have bd : ‖G v‖^2≤C*‖G v‖ := by
    calc
      ‖G v‖^2 = -inner ℝ (J v) (G v) := by linarith
      _≤|inner ℝ (J v) (G v)| := neg_le_abs _
      _≤‖J v‖*‖G v‖ := abs_real_inner_le_norm _ _
      _≤C*‖G v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simpa only [vN,mul_one] using h v
  exact ⟨v,vN,actualNH_Galerkin_energy_bound_of_same_normalized_solution _ C (norm_nonneg _) C₀ bd,P⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_finite_Galerkin_bilinear_same_weak_kernel
