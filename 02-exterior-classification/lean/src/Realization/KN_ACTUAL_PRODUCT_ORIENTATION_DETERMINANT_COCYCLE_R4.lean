import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_BLOCK_TRUE_PRODUCT_ORIENTATION_R2
import MODEL_FOUNDATION_R3

/-! The exact product orientation in the published KN target has a
Jacobian determinant cocycle on all of its actual tangent frames.
The factor one-half is precisely the two alternating angular slots. -/
namespace EMClassification.KNConverse
open Set Matrix Function
open scoped BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
local notation "Mat4" => Matrix Ix4 Ix4 ℝ

def knActualOrientationRows (a b c d:Ix4→ℝ) : Mat4 :=
  fun i=>![a,b,c,d] i

theorem kn_actual_orientation_rows_det_same_permutation_word
    (a b c d:Ix4→ℝ) :
    (knActualOrientationRows a b c d).det=
      ∑σ:Equiv.Perm Ix4, (((Equiv.Perm.sign σ:ℤ):ℝ))*a (σ 0)*b (σ 1)*c (σ 2)*d (σ 3) := by
  rw [←Matrix.det_transpose,Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  simp [Matrix.transpose_apply,Fin.prod_univ_four,knActualOrientationRows,Units.smul_def,mul_assoc]

theorem kn_actual_orientation_rows_swap_angles_changes_sign
    (a b c d:Ix4→ℝ) :
    (knActualOrientationRows a b d c).det= -(knActualOrientationRows a b c d).det := by
  let σ:Equiv.Perm Ix4:=Equiv.swap 2 3
  have A : knActualOrientationRows a b d c=(knActualOrientationRows a b c d).submatrix σ id:=by
    ext i j
    fin_cases i <;> simp [knActualOrientationRows,σ,Equiv.swap_apply_def]
  rw [A,Matrix.det_permute]
  simp [σ]

def knActualAlternatingProductVolume (n:Spatial) (a b:Ix4→ℝ) (c:Ix3→Ix4→ℝ) : ℝ :=
  (∑σ:Equiv.Perm Ix4, (((Equiv.Perm.sign σ:ℤ):ℝ))*a (σ 0)*b (σ 1)*
    crossVolume n (fun i=>c i (σ 2)) (fun i=>c i (σ 3))/2)

theorem kn_actual_same_alternating_product_volume_three_exact_determinants
    (n:Spatial) (a b:Ix4→ℝ) (c:Ix3→Ix4→ℝ) :
    knActualAlternatingProductVolume n a b c=
      n 0*(knActualOrientationRows a b (c 1) (c 2)).det+
      n 1*(knActualOrientationRows a b (c 2) (c 0)).det+
      n 2*(knActualOrientationRows a b (c 0) (c 1)).det := by
  let D:=fun i j:Ix3=>(knActualOrientationRows a b (c i) (c j)).det
  let w:=fun (i j:Ix3) (σ:Equiv.Perm Ix4)=>(((Equiv.Perm.sign σ:ℤ):ℝ))*a (σ 0)*b (σ 1)*c i (σ 2)*c j (σ 3)
  have A (i j:Ix3):∑σ,w i j σ=D i j:=(kn_actual_orientation_rows_det_same_permutation_word a b (c i) (c j)).symm
  have B (i j:Ix3):D j i= -D i j:=kn_actual_orientation_rows_swap_angles_changes_sign a b (c i) (c j)
  have Q (σ:Equiv.Perm Ix4):
      (((Equiv.Perm.sign σ:ℤ):ℝ))*a (σ 0)*b (σ 1)*
          crossVolume n (fun i=>c i (σ 2)) (fun i=>c i (σ 3))/2=
      (n 0*(w 1 2 σ-w 2 1 σ)+n 1*(w 2 0 σ-w 0 2 σ)+n 2*(w 0 1 σ-w 1 0 σ))/2 := by
    unfold crossVolume w
    ring
  unfold knActualAlternatingProductVolume
  simp_rw [Q,←Finset.sum_div,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,A]
  rw [B 1 2,B 2 0,B 0 1]
  ring

theorem kn_actual_true_product_orientation_changes_by_real_det
    (n:Spatial) (a b a' b':Ix4→ℝ) (c c':Ix3→Ix4→ℝ) (J:Mat4)
    (A:∀i j:Ix3,knActualOrientationRows a' b' (c' i) (c' j)=knActualOrientationRows a b (c i) (c j)*J) :
    knActualAlternatingProductVolume n a' b' c'=knActualAlternatingProductVolume n a b c*J.det := by
  rw [kn_actual_same_alternating_product_volume_three_exact_determinants,
    kn_actual_same_alternating_product_volume_three_exact_determinants]
  simp only [A,Matrix.det_mul]
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_orientation_rows_det_same_permutation_word
#print axioms EMClassification.KNConverse.kn_actual_same_alternating_product_volume_three_exact_determinants
#print axioms EMClassification.KNConverse.kn_actual_true_product_orientation_changes_by_real_det
