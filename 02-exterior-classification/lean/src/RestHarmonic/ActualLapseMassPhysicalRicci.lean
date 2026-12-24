import integration_tod3.RestActualLapseMassExhaustion
import TOD2_NORM_ACTUAL_STRESS_PULLBACK_R3
import TOD2_NORM_ACTUAL_RICCI_HAMILTONIAN_SLOTS

/-! The original maximal graph Ricci term uses the same physical
Maxwell field. The genuine real normal-frame energy is a sum of
squares, and vanishing kills the entire two-form, not only its
electric contraction. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter MeasureTheory Tod4 SpinClifford
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_two_slot_sum_squares_zero
    {I J : Type*} [Fintype I] [Fintype J] (v : I→J→ℝ)
    (H : (∑ i,∑ j,(v i j)^2)=0) :
    ∀ i j,v i j=0 := by
  intro i j
  have A : (∑ k,(v i k)^2)≤0 := (Finset.single_le_sum
    (fun k _=>Finset.sum_nonneg (fun l _=>sq_nonneg (v k l))) (Finset.mem_univ i)).trans_eq H
  have B : (v i j)^2≤0 := (Finset.single_le_sum
    (fun k _=>sq_nonneg (v i k)) (Finset.mem_univ j)).trans A
  have E : (v i j)^2=0 := le_antisymm B (sq_nonneg _)
  rw [pow_two] at E
  rcases mul_eq_zero.mp E with h | h <;> exact h

theorem rest_mass_actual_frame_slots_zero_iff_twoform_zero
    (G F : Cov2) (x : SpaceTimeModel) (e : Ix4→SpaceTimeModel)
    (orth : ∀ i j,chartB G x (e i) (e j)=normDFrame i j) :
    normFramePullMat (normFrameRows e) (F x)=0 ↔ F x=0 := by
  let P := normFrameRows e
  have gram := norm_frame_gram_from_actual_ortho G x e orth
  have pos : normDFrame.det≠0 := by
    have D := congrArg Matrix.det normDFrame_involution
    rw [Matrix.det_mul,Matrix.det_one] at D
    intro h
    rw [h,zero_mul] at D
    exact zero_ne_one D
  have p : IsUnit P.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have D := congrArg Matrix.det gram
    change (P*G x*P.transpose).det=normDFrame.det at D
    rw [Matrix.det_mul,Matrix.det_mul,h,zero_mul,zero_mul] at D
    exact pos D.symm
  have pt : IsUnit P.transpose.det := by rwa [Matrix.det_transpose]
  constructor
  · intro H
    change P*F x*P.transpose=0 at H
    calc
      F x=(P⁻¹*P)*F x*(P.transpose*(P.transpose)⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ p,Matrix.mul_nonsing_inv _ pt,one_mul,mul_one]
      _=P⁻¹*(P*F x*P.transpose)*(P.transpose)⁻¹ := by noncomm_ring
      _=0 := by rw [H,mul_zero,zero_mul]
  · intro h
    change P*F x*P.transpose=0
    rw [h,mul_zero,zero_mul]

def restMassOriginalJacobiSource (G : Cov2) (x : SpaceTimeModel)
    (e : Ix4→SpaceTimeModel) (k : Matrix Ix3 Ix3 ℝ) : ℝ :=
  (∑ i : Ix3,∑ j : Ix3,(k i j)^2)+normActualHamiltonianRicci G x e 0 0

theorem rest_mass_actual_Maxwell_normal_Ricci_nonnegative_and_zero
    (G F : Cov2) (x : SpaceTimeModel) (e : Ix4→SpaceTimeModel)
    (eq : EinsteinMaxwellAt G F x)
    (orth : ∀ i j,chartB G x (e i) (e j)=normDFrame i j)
    (alt : ∀ i j,F x i j= -F x j i) :
    0≤normActualHamiltonianRicci G x e 0 0 ∧
      (normActualHamiltonianRicci G x e 0 0=0 ↔ F x=0) := by
  let P := normFrameRows e
  let B := normFramePullMat P (F x)
  have D : 2*normActualHamiltonianRicci G x e 0 0=∑ i,∑ j,(B i j)^2 :=
    (norm_cut_ricci_tracefree_and_maxwell_energy e eq orth alt).2
  have V : 0≤∑ i,∑ j,(B i j)^2 := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>sq_nonneg _))
  refine ⟨by linarith only [D,V],?_⟩
  constructor
  · intro R
    rw [R,mul_zero] at D
    have E := rest_mass_actual_two_slot_sum_squares_zero (fun i j=>B i j) D.symm
    apply (rest_mass_actual_frame_slots_zero_iff_twoform_zero G F x e orth).1
    ext i j
    exact E i j
  · intro H
    have h : B=0 := (rest_mass_actual_frame_slots_zero_iff_twoform_zero G F x e orth).2 H
    simp only [h,Matrix.zero_apply,zero_pow (by norm_num : (2:ℕ)≠0),Finset.sum_const_zero] at D
    linarith only [D]

theorem rest_mass_actual_Jacobi_source_nonnegative_and_zero
    (G F : Cov2) (x : SpaceTimeModel) (e : Ix4→SpaceTimeModel) (k : Matrix Ix3 Ix3 ℝ)
    (eq : EinsteinMaxwellAt G F x)
    (orth : ∀ i j,chartB G x (e i) (e j)=normDFrame i j)
    (alt : ∀ i j,F x i j= -F x j i) :
    0≤restMassOriginalJacobiSource G x e k ∧
      (restMassOriginalJacobiSource G x e k=0 ↔ k=0 ∧ F x=0) := by
  have R := rest_mass_actual_Maxwell_normal_Ricci_nonnegative_and_zero G F x e eq orth alt
  have K : 0≤∑ i : Ix3,∑ j : Ix3,(k i j)^2 := Finset.sum_nonneg
    (fun i _=>Finset.sum_nonneg (fun j _=>sq_nonneg _))
  unfold restMassOriginalJacobiSource
  refine ⟨add_nonneg K R.1,?_⟩
  constructor
  · intro E
    have first : (∑ i : Ix3,∑ j : Ix3,(k i j)^2)=0 := by linarith only [E,K,R.1]
    have second : normActualHamiltonianRicci G x e 0 0=0 := by linarith only [E,K,R.1]
    refine ⟨?_,R.2.mp second⟩
    ext i j
    exact rest_mass_actual_two_slot_sum_squares_zero (fun i j=>k i j) first i j
  · rintro ⟨h,z⟩
    rw [R.2.mpr z,h]
    simp only [Matrix.zero_apply,zero_pow (by norm_num : (2:ℕ)≠0),Finset.sum_const_zero,add_zero]

theorem rest_mass_original_lapse_zero_energy_removes_gradient_and_Jacobi
    (h : SpatialCov2) (N Q : SpaceModel→ℝ) (x : SpaceModel)
    (hPos : ∀ u : Ix3→ℝ,u≠0→0<spinPhysicalQuadratic (h x)⁻¹ u)
    (N0 : 0<N x) (Q0 : 0≤Q x)
    (Z : restMassNativeLapseEnergy h N Q x=0) :
    normCutSpatialPartial N x=0 ∧ Q x=0 := by
  have H : normCutSpatialPartial N x=0 := by
    by_contra hN
    exact (ne_of_gt (rest_actual_original_lapse_energy_nonzero_from_true_gradient h N Q x hPos hN Q0)) Z
  refine ⟨H,?_⟩
  unfold restMassNativeLapseEnergy at Z
  rw [H] at Z
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add] at Z
  rcases mul_eq_zero.mp Z with A | B
  · exact ((pow_ne_zero _ N0.ne') A).elim
  · exact B

#print axioms rest_mass_actual_Maxwell_normal_Ricci_nonnegative_and_zero
#print axioms rest_mass_actual_Jacobi_source_nonnegative_and_zero
#print axioms rest_mass_original_lapse_zero_energy_removes_gradient_and_Jacobi
end
end EMClassification.Tod3.RestHarmonic
