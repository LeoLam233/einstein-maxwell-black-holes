import integration_tod3.RecoveryActualUnmarkedDevelopingHessianIsOriginalConnection

/-! Positive coercivity and transfer of the optical Gram near the real
Euclidean end. A source diagonal bound and the target's own closeness
to Delta control every entry of the spatial Jacobian; none of the
Jacobian bounds is an additional hypothesis on the physical chart. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem kn_actual_true_nine_entry_absolute_bound
    (a:Ix3→Ix3→ℝ) (E:ℝ) (bound:∀i j,|a i j|≤E) :
    |∑i:Ix3,∑j:Ix3,a i j|≤9*E := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i:Ix3,∑ _j:Ix3,E :=by
         apply Finset.sum_le_sum
         intro i _
         exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _=>bound i j))
       _ = _ :=by simp only [Fin.sum_univ_three];ring

theorem kn_actual_spatial_congruence_is_the_double_written_sum (A B:SpinRealMatrix) (i j:Ix3) :
    (A.transpose*B*A) i j=∑a:Ix3,∑b:Ix3,A a i*B a b*A b j := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem kn_actual_original_and_target_optical_grams_bound_the_true_spatial_Jacobian_entries
    (J B h:SpinRealMatrix) (gram:J.transpose*B*J=h)
    (bnd:∀i j,|(B-1) i j|≤1/18) (L:ℝ) (L0:0≤L)
    (diag:∀j,h j j≤L^2) (a j:Ix3) : |J a j|≤2*L := by
  let S:=∑k:Ix3,(J k j)^2
  have s (k:Ix3):(J k j)^2≤S:=Finset.single_le_sum (fun i _=>sq_nonneg (J i j)) (Finset.mem_univ k)
  have pair (i k:Ix3):|J i j| * |J k j|≤S:=by
    nlinarith only [sq_nonneg (|J i j| - |J k j|),sq_abs (J i j),sq_abs (J k j),s i,s k]
  have bound (i k:Ix3):|J i j*(B-1) i k*J k j|≤(1/18)*S:=by
    rw [abs_mul,abs_mul]
    calc _ = |(B-1) i k| * (|J i j| * |J k j|) :=by ring
         _ ≤ _ :=mul_le_mul (bnd i k) (pair i k) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
  have err:|(J.transpose*(B-1)*J) j j|≤9*((1/18)*S):=by
    rw [kn_actual_spatial_congruence_is_the_double_written_sum]
    exact kn_actual_true_nine_entry_absolute_bound _ _ bound
  have iden:J.transpose*J+J.transpose*(B-1)*J=h:=by
    rw [←gram];noncomm_ring
  have flat:(J.transpose*J) j j=S:=by
    rw [Matrix.mul_apply]
    change (∑k:Ix3,J k j*J k j)=_
    simp only [S,pow_two]
  have eq:=congrArg (fun q:SpinRealMatrix=>q j j) iden
  change (J.transpose*J) j j+(J.transpose*(B-1)*J) j j=h j j at eq
  rw [flat] at eq
  have sl:S≤(2*L)^2:=by nlinarith only [(abs_le.mp err).1,eq,diag j,sq_nonneg L]
  exact actual_native_developing_component_price J (J.transpose*J) rfl (2*L) (mul_nonneg (by norm_num) L0) a j (flat ▸ sl)

theorem kn_actual_bounded_Jacobian_controls_the_full_defect_between_euclidean_and_physical_Gram
    (J B h:SpinRealMatrix) (gram:J.transpose*B*J=h) (L E:ℝ) (L0:0≤L) (E0:0≤E)
    (jac:∀i j,|J i j|≤L) (priced:∀i j,|(B-1) i j|≤E) (i j:Ix3) :
    |(J.transpose*J) i j-h i j|≤9*L^2*E := by
  have both (a b:Ix3):|J a i*(B-1) a b*J b j|≤L^2*E:=by
    rw [abs_mul,abs_mul]
    refine (mul_le_mul (mul_le_mul (jac a i) (priced a b) (abs_nonneg _) L0) (jac b j) (abs_nonneg _) (mul_nonneg L0 E0)).trans_eq ?_
    ring
  have step:=kn_actual_true_nine_entry_absolute_bound _ _ both
  rw [←kn_actual_spatial_congruence_is_the_double_written_sum] at step
  have exact₀:J.transpose*J-h= -(J.transpose*(B-1)*J):=by rw [←gram];noncomm_ring
  have e:=congrArg (fun q:SpinRealMatrix=>q i j) exact₀
  change (J.transpose*J) i j-h i j= -((J.transpose*(B-1)*J) i j) at e
  rw [e,abs_neg]
  exact step.trans_eq (by ring)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_original_and_target_optical_grams_bound_the_true_spatial_Jacobian_entries
#print axioms EMClassification.Tod3.Recovery.kn_actual_bounded_Jacobian_controls_the_full_defect_between_euclidean_and_physical_Gram
