import integration_tod3.SpinActualBarycentricCommonStarsOnARealCoreAreContractible

/-! Quantitative adapted-mesh step for the original compact spatial
core. Within one actual tetrahedron every genuine nested face
barycenter pair costs at most 3/4 of the original native diameter.
This is independent of the coordinates of the containing manifold. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 15000000

variable {I V : Type*} [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V]

def actualSpinFinitePhysicalMeshBarycenter (p : I→V) (t : Finset I) : V :=
  (t.card:ℝ)⁻¹ • ∑ i∈t,p i

theorem actual_spin_the_barycenter_minus_a_fixed_point_is_the_true_average_of_its_displacements
    (p : I→V) (t : Finset I) (ht : t.Nonempty) (v : V) :
    actualSpinFinitePhysicalMeshBarycenter p t-v=
      (t.card:ℝ)⁻¹ • ∑ i∈t,(p i-v) := by
  have P : 0<(t.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ht
  rw [Finset.sum_sub_distrib,smul_sub]
  have E : (∑ _∈t,v)=(t.card:ℝ) • v := by
    simp only [Finset.sum_const,Nat.cast_smul_eq_nsmul]
  rw [E,smul_smul,inv_mul_cancel₀ P.ne',one_smul]
  rfl

theorem actual_spin_the_true_average_displacement_of_any_real_face_is_bounded_by_its_vertex_price
    (p : I→V) (t : Finset I) (ht : t.Nonempty) (v : V)
    (D : ℝ) (price : ∀ i∈t,‖p i-v‖≤D) :
    ‖actualSpinFinitePhysicalMeshBarycenter p t-v‖≤D := by
  have P : 0<(t.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ht
  rw [actual_spin_the_barycenter_minus_a_fixed_point_is_the_true_average_of_its_displacements p t ht v,
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr P)]
  have C : ‖∑ i∈t,(p i-v)‖≤(t.card:ℝ)*D := by
    calc
      _≤∑ i∈t,‖p i-v‖ := norm_sum_le _ _
      _≤∑ _∈t,D := Finset.sum_le_sum price
      _=_ := by simp [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left C (inv_nonneg.mpr P.le)).trans_eq (by
    rw [←mul_assoc,inv_mul_cancel₀ P.ne',one_mul])

theorem actual_spin_each_real_nested_face_pair_in_a_native_tetrahedron_contracts_the_actual_mesh_size_by_three_quarters
    (p : I→V) (s t : Finset I) (s0 : s.Nonempty) (st : s⊆t) (t4 : t.card≤4)
    (D : ℝ) (D₀ : 0≤D) (size : ∀ i∈t,∀ j∈t,‖p i-p j‖≤D) :
    ‖actualSpinFinitePhysicalMeshBarycenter p t-actualSpinFinitePhysicalMeshBarycenter p s‖≤(3/4:ℝ)*D := by
  let m := actualSpinFinitePhysicalMeshBarycenter p s
  have T₀ : t.Nonempty := s0.mono st
  have Tp : 0<(t.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr T₀
  have Sp : 1≤(s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr s0
  have tB : (t.card:ℝ)≤4 := by exact_mod_cast t4
  have C (i : I) (hi : i∈t) : ‖p i-m‖≤D := by
    rw [norm_sub_rev]
    exact actual_spin_the_true_average_displacement_of_any_real_face_is_bounded_by_its_vertex_price
      p s s0 (p i) D (fun j hj=>size j (st hj) i hi)
  have zero : ∑ i∈s,(p i-m)=0 := by
    have Q := actual_spin_the_barycenter_minus_a_fixed_point_is_the_true_average_of_its_displacements p s s0 m
    change m-m=(s.card:ℝ)⁻¹ • ∑ i∈s,(p i-m) at Q
    rw [sub_self] at Q
    have S : (s.card:ℝ)≠0 := (zero_lt_one.trans_le Sp).ne'
    have R := congrArg (fun v : V=>(s.card:ℝ) • v) Q
    rwa [smul_zero,smul_smul,mul_inv_cancel₀ S,one_smul,eq_comm] at R
  have read : ∑ i∈t,(p i-m)=∑ i∈t\s,(p i-m) := by
    have H := Finset.sum_sdiff (f:=fun i=>p i-m) st
    rwa [zero,add_zero,eq_comm] at H
  have B : ‖∑ i∈t\s,(p i-m)‖≤((t\s).card:ℝ)*D := by
    calc
      _≤∑ i∈t\s,‖p i-m‖ := norm_sum_le _ _
      _≤∑ _∈t\s,D := Finset.sum_le_sum (fun i hi=>C i (Finset.mem_sdiff.mp hi).1)
      _=_ := by simp [Finset.sum_const,nsmul_eq_mul]
  have cardN : (t\s).card+s.card=t.card := by
    rw [Finset.card_sdiff_of_subset st,Nat.sub_add_cancel (Finset.card_le_card st)]
  have cardR : ((t\s).card:ℝ)+(s.card:ℝ)=(t.card:ℝ) := by exact_mod_cast cardN
  have rel : ((t\s).card:ℝ)/(t.card:ℝ)≤(3/4:ℝ) := by
    apply (div_le_iff₀ Tp).2
    linarith only [cardR,Sp,tB]
  change ‖actualSpinFinitePhysicalMeshBarycenter p t-m‖≤_
  rw [actual_spin_the_barycenter_minus_a_fixed_point_is_the_true_average_of_its_displacements p t T₀ m,
    read,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr Tp)]
  calc
    _≤(t.card:ℝ)⁻¹*(((t\s).card:ℝ)*D) := mul_le_mul_of_nonneg_left B (inv_nonneg.mpr Tp.le)
    _=(((t\s).card:ℝ)/(t.card:ℝ))*D := by rw [div_eq_mul_inv];ring
    _≤_ := mul_le_mul_of_nonneg_right rel D₀

#print axioms actual_spin_each_real_nested_face_pair_in_a_native_tetrahedron_contracts_the_actual_mesh_size_by_three_quarters
end
end EMClassification.Tod3.SpinObstruction

