import TOD2_NORM_AF_MATRIX_R5
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Nonsingularity and uniform inverse for the actual asymptotic
positive three-metric before any radius- or direction-dependent
frame is selected. -/
namespace EMClassification
open Set Function Filter
open scoped Topology BigOperators Matrix
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 3200000

theorem norm_original_cut_metric_det_unit_of_coercive (m : Matrix Ix3 Ix3 ℝ)
    (h : ∀v:Ix3→ℝ,(1/2)*(∑i,(v i)^2)≤∑i,∑j,m i j*v i*v j) :
    IsUnit m.det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w e
  let z := v-w
  have z0 : m *ᵥ z=0 := by
    unfold z
    rw [Matrix.mulVec_sub,e,sub_self]
  have p : ∑i,∑j,m i j*z i*z j=0 := by
    calc
      _ = ∑i,((m *ᵥ z) i)*z i := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [z0];simp
  have H := h z
  rw [p] at H
  have v0 (i : Ix3) : z i=0 := by
    have L : (z i)^2≤∑k,(z k)^2 :=
      Finset.single_le_sum (s:=Finset.univ) (f:=fun k:Ix3=>(z k)^2)
        (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
    nlinarith only [H,L,sq_nonneg (z i)]
  funext i
  exact sub_eq_zero.mp (v0 i)

theorem norm_original_cut_metric_inverse_uniform (m : Matrix Ix3 Ix3 ℝ)
    (h : ∀i j, |m i j-(if i=j then 1 else 0)|≤1/6) (i j : Ix3) :
    |m⁻¹ i j|≤2 := by
  classical
  let e : Matrix Ix3 Ix3 ℝ := m-1
  let v : Ix3→ℝ := fun k=>m⁻¹ k j
  have inv := norm_original_cut_metric_det_unit_of_coercive m (fun z=>original_af_small_matrix_coercive m h z)
  have EQ : m * m⁻¹=1 := Matrix.mul_nonsing_inv _ inv
  have w (k : Ix3) : v k = (if k=j then 1 else 0)-∑l,e k l*v l := by
    have E := congrArg (fun A:Matrix Ix3 Ix3 ℝ=>A k j) EQ
    have D : (∑l,m k l*v l)=(if k=j then 1 else 0) := by
      simpa [Matrix.mul_apply,Matrix.one_apply,v] using E
    have Q : (∑l,e k l*v l)=(∑l,m k l*v l)-v k := by
      change (∑l,(m k l-(1:Matrix Ix3 Ix3 ℝ) k l)*v l)=_
      simp [Matrix.one_apply,sub_mul,Finset.sum_sub_distrib,ite_mul]
    rw [Q,D]
    ring
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image Finset.univ (fun k=>|v k|)
    (Finset.univ_nonempty : (Finset.univ : Finset Ix3).Nonempty)
  let B := |v k|
  have B0 : 0≤B := abs_nonneg _
  have P : |∑l,e k l*v l|≤B/2 := by
    calc
      _ ≤ ∑l,|e k l*v l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑_l:Ix3,(1/6)*B := by
        apply Finset.sum_le_sum
        intro l hl
        rw [abs_mul]
        exact mul_le_mul (by simpa [e,Matrix.one_apply] using h k l) (hmax l hl) (abs_nonneg _) (by norm_num)
      _ = _ := by simp;ring
  have q : |(if k=j then 1 else (0:ℝ))|≤1 := by split <;> norm_num
  have top : B≤1+B/2 := by
    calc
      B = |(if k=j then (1:ℝ) else 0)-∑l,e k l*v l| := congrArg abs (w k)
      _ ≤ |(if k=j then (1:ℝ) else 0)|+|∑l,e k l*v l| := abs_sub _ _
      _ ≤ 1+B/2 := add_le_add q P
  exact (hmax i (Finset.mem_univ i)).trans (by linarith only [top,B0])

end
end EMClassification
#print axioms EMClassification.norm_original_cut_metric_det_unit_of_coercive
#print axioms EMClassification.norm_original_cut_metric_inverse_uniform
