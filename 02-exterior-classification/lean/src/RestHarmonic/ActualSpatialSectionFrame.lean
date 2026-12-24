import integration_tod3.RestActualSpatialKomarOrientation
import integration_tod3.SpinActualSpatialJacobianPiola

/-! The projected spatial orientation is the actual ambient
orientation after placing the same stationary generator first.
This small calculation records the physical transition signs,
not a sign chosen from an arbitrary component of Maxwell. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Matrix SpinClifford
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def restMassActualSectionFrame (T : SpaceTimeModel) (L : SpaceModel→L[ℝ]SpaceTimeModel) :
    Matrix Ix4 Ix4 ℝ :=
  Matrix.of (fun (a j : Ix4)=>Fin.cases (T a) (fun i : Ix3=>L (endUnitAxis i) a) j)

theorem rest_mass_actual_spatial_block_reads_columns (J : Matrix Ix3 Ix3 ℝ) :
    (∀ a : Ix4,restMassActualSpatialBlockExtended J a 0=if a=0 then 1 else 0) ∧
    (∀ j : Ix3,restMassActualSpatialBlockExtended J 0 j.succ=0) ∧
    (∀ a j : Ix3,restMassActualSpatialBlockExtended J a.succ j.succ=J a j) := by
  unfold restMassActualSpatialBlockExtended
  refine ⟨?_,?_,?_⟩
  · intro a
    refine Fin.cases ?_ (fun i=>?_) a
    · simp
    · simp [Matrix.updateRow_apply]
  · intro j
    simp [Matrix.updateRow_apply]
  · intro a j
    simp [Matrix.updateRow_apply]

theorem rest_mass_actual_section_frame_transition
    (K : Matrix Ix4 Ix4 ℝ) (J : Matrix Ix3 Ix3 ℝ)
    (T U : SpaceTimeModel) (P Q : SpaceModel→L[ℝ]SpaceTimeModel)
    (first : ∀ a,(∑ b : Ix4,K a b*T b)=U a)
    (spatial : ∀ a i,(∑ b : Ix4,K a b*P (endUnitAxis i) b)=
      ∑ j : Ix3,Q (endUnitAxis j) a*J j i) :
    K*restMassActualSectionFrame T P=restMassActualSectionFrame U Q*restMassActualSpatialBlockExtended J := by
  obtain ⟨j0,j00,j11⟩ := rest_mass_actual_spatial_block_reads_columns J
  ext a i
  refine Fin.cases ?_ (fun j=>?_) i
  · change (∑ b : Ix4,K a b*T b)=
      ∑ b : Ix4,restMassActualSectionFrame U Q a b*restMassActualSpatialBlockExtended J b 0
    rw [first]
    simp [j0,mul_ite,restMassActualSectionFrame]
  · change (∑ b : Ix4,K a b*P (endUnitAxis j) b)=
      ∑ b : Ix4,restMassActualSectionFrame U Q a b*restMassActualSpatialBlockExtended J b j.succ
    rw [spatial]
    simp only [Fin.sum_univ_succ,j00,mul_zero,zero_add,j11]
    rfl

theorem rest_mass_actual_orientation_cocycle_mul_abs {a b d : ℝ}
    (A : a=1 ∨ a= -1) (B : b=1 ∨ b= -1) (P : 0<a*b*d) :
    a*d=b*|d| := by
  rcases A with ha|ha <;> rcases B with hb|hb <;> rw [ha,hb] at P ⊢
  · have h : 0<d := by simpa only [one_mul] using P
    simp [abs_of_pos h]
  · have h : d<0 := by simpa only [one_mul,neg_one_mul,neg_pos] using P
    simp [abs_of_neg h]
  · have h : d<0 := by simpa only [mul_one,neg_one_mul,neg_pos] using P
    simp [abs_of_neg h]
  · have h : 0<d := by norm_num at P; exact P
    simp [abs_of_pos h]

theorem rest_mass_actual_det_orientation_locally_constant
    {X : Type*} [TopologicalSpace X] (D : X→ℝ) (x : X) (hC : ContinuousAt D x) (h : D x≠0) :
    (restMassActualDetOrientation ∘ D)=ᶠ[𝓝 x]
      (fun _=>restMassActualDetOrientation (D x)) := by
  rcases lt_or_gt_of_ne h with n|p
  · filter_upwards [hC.eventually (Iio_mem_nhds n)] with y h
    change D y<0 at h
    have f (u : ℝ) (hu : u<0) : restMassActualDetOrientation u= -1 := by
      unfold restMassActualDetOrientation
      rw [abs_of_neg hu,div_neg,div_self hu.ne]
    exact (f _ h).trans (f _ n).symm
  · filter_upwards [hC.eventually (Ioi_mem_nhds p)] with y h
    change 0<D y at h
    have f (u : ℝ) (hu : 0<u) : restMassActualDetOrientation u=1 := by
      unfold restMassActualDetOrientation
      rw [abs_of_pos hu,div_self hu.ne']
    exact (f _ h).trans (f _ p).symm

#print axioms rest_mass_actual_spatial_block_reads_columns
#print axioms rest_mass_actual_section_frame_transition
#print axioms rest_mass_actual_orientation_cocycle_mul_abs
#print axioms rest_mass_actual_det_orientation_locally_constant
end
end EMClassification.Tod3.RestHarmonic
