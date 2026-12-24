import integration_tod3.RecoveryActualUnmarkedDevelopmentReadsOriginalMetric
import integration_tod3.SpinActualMarkedPhysicalFibre
import integration_tod3.RestActualSpatialSectionFrame
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The copy has opposite orientation. In three dimensions the whole
negated copied coframe has the desired handedness, while its spin
transition rotations are unchanged because minus the identity is
central. The actual Cartesian annular inversion has exact Jacobian
determinant minus the inverse sixth power of the original radius. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic PairedGeometry
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

theorem actual_spin_the_same_cartesian_inversion_has_its_full_physical_Jacobian_slots
    (x : SpaceModel) (hx : x≠0) (i j : Ix3) :
    actualSpatialTransferMatrix (fderiv ℝ (fun z : SpaceModel=>((‖z‖^2)⁻¹:ℝ) • z) x) i j=
      (‖x‖^2)⁻¹*(1:SpinRealMatrix) i j-2*((‖x‖^2)⁻¹)^2*x i*x j := by
  let s : ℝ := ‖x‖^2
  have h : 0<s := pow_pos (norm_pos_iff.mpr hx) _
  have N := (hasFDerivAt_id x).norm_sq
  have I := (hasDerivAt_inv h.ne').comp_hasFDerivAt x N
  have D := I.fun_smul (hasFDerivAt_id x)
  have E : HasFDerivAt (fun z : SpaceModel=>((‖z‖^2)⁻¹:ℝ) • z) _ x := D
  have u : inner ℝ x (endUnitAxis j)=x j := by
    rw [real_inner_comm,endUnitAxis_basis,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
    simp
  have k : endUnitAxis j i=(1:SpinRealMatrix) i j := by
    by_cases hi : i=j
    · subst i
      simp [endUnitAxis,Matrix.one_apply]
    · simp [endUnitAxis,Matrix.one_apply,hi,Ne.symm hi]
  have d : fderiv ℝ (fun z : SpaceModel=>((‖z‖^2)⁻¹:ℝ) • z) x (endUnitAxis j)=
      s⁻¹ • endUnitAxis j + (-(s^2)⁻¹ * (2*x j)) • x := by
    rw [E.fderiv]
    simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,innerSL_apply_apply,
      Function.comp_apply,id_eq,smul_eq_mul,u]
    all_goals norm_num [nsmul_eq_mul,s]
  rw [actual_spatial_transfer_axis,d]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,k]
  change s⁻¹*(1:SpinRealMatrix) i j + (-(s^2)⁻¹*(2*x j))*x i=
    s⁻¹*(1:SpinRealMatrix) i j-2*(s⁻¹)^2*x i*x j
  rw [← inv_pow]
  ring

theorem actual_spin_the_true_cartesian_annular_inversion_has_negative_physical_determinant
    (x : SpaceModel) (hx : x≠0) :
    (actualSpatialTransferMatrix (fderiv ℝ (fun z : SpaceModel=>((‖z‖^2)⁻¹:ℝ) • z) x)).det=
       -((‖x‖^2)⁻¹)^3 := by
  let s : ℝ := ‖x‖^2
  have S : x 0^2+x 1^2+x 2^2=s := by
    simpa only [s,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs] using (EuclideanSpace.norm_sq_eq x).symm
  have h : s≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  calc
    _=s⁻¹^3-2*s⁻¹^4*(x 0^2+x 1^2+x 2^2) := by
      rw [Matrix.det_fin_three]
      simp only [actual_spin_the_same_cartesian_inversion_has_its_full_physical_Jacobian_slots x hx]
      simp [Matrix.one_apply,s]
      ring
    _= -s⁻¹^3 := by rw [S]; field_simp; ring
    _=_ := rfl

variable {M : Type*} [TopologicalSpace M]

theorem actual_spin_the_real_copy_has_negative_Jacobian_in_its_one_native_crossing_chart
    (e : OpenPartialHomeomorph M SpaceModel) (ρ : M→M)
    (ret : ∀ x∈e.source,e (ρ x)=((‖e x‖^2)⁻¹:ℝ) • e x)
    (y : SpaceModel) (hy : y∈e.target) (yn : y≠0) :
    (actualSpatialTransferMatrix (fderiv ℝ (e ∘ ρ ∘ e.symm) y)).det=
      -((‖y‖^2)⁻¹)^3 ∧
    (actualSpatialTransferMatrix (fderiv ℝ (e ∘ ρ ∘ e.symm) y)).det<0 := by
  have g : (e ∘ ρ ∘ e.symm)=ᶠ[𝓝 y] (fun z : SpaceModel=>((‖z‖^2)⁻¹:ℝ) • z) := by
    filter_upwards [e.open_target.eventually_mem hy] with z hz
    change e (ρ (e.symm z))=((‖z‖^2)⁻¹:ℝ) • z
    rw [ret (e.symm z) (e.map_target hz),e.right_inv hz]
  rw [g.fderiv_eq,actual_spin_the_true_cartesian_annular_inversion_has_negative_physical_determinant y yn]
  exact ⟨rfl,neg_lt_zero.mpr (pow_pos (inv_pos.mpr (pow_pos (norm_pos_iff.mpr yn) 2)) _)⟩

theorem actual_spin_the_negative_copy_coframe_reads_the_same_handedness_in_the_shared_true_crossing_coordinate
    (P D : SpinRealMatrix) (h : D.det<0) :
    restMassActualDetOrientation ((-P)*D).det=restMassActualDetOrientation P.det := by
  have n : (-P).det= -P.det := by
    rw [Matrix.det_neg]
    norm_num [Ix3]
  have m : ((-P)*D).det=P.det*(-D.det) := by
    rw [Matrix.det_mul,n]
    ring
  rw [m,rest_mass_actual_det_orientation_product]
  unfold restMassActualDetOrientation
  rw [abs_of_pos (neg_pos.mpr h),div_self (neg_ne_zero.mpr h.ne),mul_one]

theorem actual_spin_both_negative_copy_coframes_retain_the_same_true_spin_rotation
    (P Q D : SpinRealMatrix) (q : NativeSpinQuaternion) (h : Q*D=nativeSpinQMatrix q*P) :
    (-Q)*D=nativeSpinQMatrix q*(-P) := by
  rw [Matrix.neg_mul,Matrix.mul_neg,h]

theorem actual_spin_the_same_true_crossing_sees_identical_handedness_from_the_original_frame_and_its_literal_opposite_copy
    (e a b : OpenPartialHomeomorph M SpaceModel) (ρ : M≃ₜ M) (inv : ∀ q,ρ (ρ q)=q)
    (copy : b=ρ.toOpenPartialHomeomorph.trans a)
    (x : M) (hx : x∈e.source) (hr : ρ x∈e.source) (xn : e (ρ x)≠0)
    (ret : ∀ q∈e.source,e (ρ q)=((‖e q‖^2)⁻¹:ℝ) • e q)
    (df : DifferentiableAt ℝ (a ∘ e.symm) (e x)) (P : SpinRealMatrix) :
    restMassActualDetOrientation ((-P)*actualSpatialTransferMatrix
      (fderiv ℝ (b ∘ e.symm) (e (ρ x)))).det=
    restMassActualDetOrientation (P*actualSpatialTransferMatrix
      (fderiv ℝ (a ∘ e.symm) (e x))).det := by
  let z := e (ρ x)
  let R := e ∘ ρ ∘ e.symm
  let F := a ∘ e.symm
  let G := b ∘ e.symm
  have Rz : R z=e x := by
    change e (ρ (e.symm (e (ρ x))))=e x
    rw [e.left_inv hr,inv]
  have zv : z∈e.target := e.map_source hr
  let V := e.target∩e.symm ⁻¹'(ρ ⁻¹'e.source)
  have Vo : IsOpen V := e.symm.continuousOn.isOpen_inter_preimage e.open_target (e.open_source.preimage ρ.continuous)
  have zV : z∈V := by
    refine ⟨zv,?_⟩
    change ρ (e.symm (e (ρ x)))∈e.source
    rw [e.left_inv hr,inv]
    exact hx
  have comp : G=ᶠ[𝓝 z]F ∘ R := (Vo.eventually_mem zV).mono (fun q hq=>by
    change b (e.symm q)=a (e.symm (e (ρ (e.symm q))))
    rw [copy]
    change a (ρ (e.symm q))=a (e.symm (e (ρ (e.symm q))))
    rw [e.left_inv hq.2])
  have rInv : R=ᶠ[𝓝 z](fun y : SpaceModel=>((‖y‖^2)⁻¹:ℝ) • y) := by
    filter_upwards [e.open_target.eventually_mem zv] with y hy
    change e (ρ (e.symm y))=((‖y‖^2)⁻¹:ℝ) • y
    rw [ret _ (e.map_target hy),e.right_inv hy]
  have zr : 0<‖z‖^2 := pow_pos (norm_pos_iff.mpr xn) 2
  have S := (hasDerivAt_inv zr.ne').comp_hasFDerivAt z ((hasFDerivAt_id z).norm_sq)
  have rd : DifferentiableAt ℝ R z :=
    ((S.fun_smul (hasFDerivAt_id z)).differentiableAt).congr_of_eventuallyEq rInv
  have ff : DifferentiableAt ℝ F (R z) := by
    rw [Rz]
    exact df
  let A := actualSpatialTransferMatrix (fderiv ℝ F (e x))
  let D := actualSpatialTransferMatrix (fderiv ℝ R z)
  have M : actualSpatialTransferMatrix (fderiv ℝ G z)=A*D := by
    rw [comp.fderiv_eq,(ff.hasFDerivAt.comp z rd.hasFDerivAt).fderiv,actual_spatial_transfer_comp,Rz]
  have eD : D.det<0 := (actual_spin_the_real_copy_has_negative_Jacobian_in_its_one_native_crossing_chart e ρ ret z zv xn).2
  change restMassActualDetOrientation ((-P)*actualSpatialTransferMatrix (fderiv ℝ G z)).det=
    restMassActualDetOrientation (P*A).det
  rw [M,←Matrix.mul_assoc,Matrix.neg_mul]
  exact actual_spin_the_negative_copy_coframe_reads_the_same_handedness_in_the_shared_true_crossing_coordinate (P*A) D eD

#print axioms actual_spin_the_true_cartesian_annular_inversion_has_negative_physical_determinant
#print axioms actual_spin_the_real_copy_has_negative_Jacobian_in_its_one_native_crossing_chart
#print axioms actual_spin_the_negative_copy_coframe_reads_the_same_handedness_in_the_shared_true_crossing_coordinate
#print axioms actual_spin_both_negative_copy_coframes_retain_the_same_true_spin_rotation
#print axioms actual_spin_the_same_true_crossing_sees_identical_handedness_from_the_original_frame_and_its_literal_opposite_copy
end
end EMClassification.Tod3.SpinEnd
