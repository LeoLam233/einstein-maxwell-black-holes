import integration_tod3.SpinActualTheChosenPhysicalAngularSphereHasAnExplicitSixVertexOctahedralBarycentricMarking

/-! The six explicit signed weights fill the whole actual original
sphere, with genuinely continuous inverse radial normalization.
The finite angle complex can therefore be transported through the
same original spherical collar marking. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function Metric SpinClifford Tod4 RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 17200000

theorem actual_spin_the_true_angular_L1_radius_scales_exactly_under_nonnegative_rescalings
    (x : SpaceModel) (c : ℝ) (hc : 0≤c) :
    actualSpinAngularL1 (c • x)=c*actualSpinAngularL1 x := by
  unfold actualSpinAngularL1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change |c*x i|=c*|x i|
  rw [abs_mul,abs_of_nonneg hc]

theorem actual_spin_same_octahedral_difference_vector_is_nonzero_on_its_barycentric_complex
    (v : actualSpinBarycentricUnderlying actualSpinOctahedralComplex) :
    actualSpinOctahedralDifferenceVector v.val≠0 := by
  intro h
  have E := (actual_spin_one_barycentric_angular_point_reads_its_unique_signed_parts_and_actual_L1_radius_one v).2
  rw [h] at E
  simp [actualSpinAngularL1] at E

def actualSpinPhysicalAngleToOctahedral (x : ActualEndUnitSphere) :
    actualSpinBarycentricUnderlying actualSpinOctahedralComplex := by
  have H : ‖x.val‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using x.property
  have x0 : x.val≠0 := by
    intro E
    rw [E,norm_zero] at H
    norm_num at H
  exact ⟨actualSpinAngularOctahedronWeights x.val,
    actual_spin_every_nonzero_actual_spatial_angular_point_gives_a_genuine_octahedron_barycentric_point
      x.val x0⟩

def actualSpinOctahedralToPhysicalAngle
    (v : actualSpinBarycentricUnderlying actualSpinOctahedralComplex) : ActualEndUnitSphere := by
  let x := actualSpinOctahedralDifferenceVector v.val
  have h : x≠0 := actual_spin_same_octahedral_difference_vector_is_nonzero_on_its_barycentric_complex v
  refine ⟨‖x‖⁻¹ • x,?_⟩
  change dist (‖x‖⁻¹ • x) 0=1
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem actual_spin_the_real_unit_angle_and_barycentric_octahedron_are_inverse_as_the_same_physical_angular_marking :
    LeftInverse actualSpinOctahedralToPhysicalAngle actualSpinPhysicalAngleToOctahedral ∧
      RightInverse actualSpinOctahedralToPhysicalAngle actualSpinPhysicalAngleToOctahedral := by
  constructor
  · intro x
    apply Subtype.ext
    let r := actualSpinAngularL1 x.val
    have n : ‖x.val‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using x.property
    have x0 : x.val≠0 := fun h=>one_ne_zero (n.symm.trans (by rw [h,norm_zero]))
    have rp : 0<r := actual_spin_positive_angular_L1_radius_of_every_nonzero_original_spatial_point x.val x0
    have E : actualSpinOctahedralDifferenceVector (actualSpinAngularOctahedronWeights x.val)=r⁻¹ • x.val := by
      apply PiLp.ext
      intro i
      change actualSpinOctahedralDifferenceVector (actualSpinAngularOctahedronWeights x.val) i=r⁻¹*x.val i
      rw [actual_spin_octahedral_difference_of_the_original_angular_weights_recovers_the_same_scaled_true_spatial_vector,
        div_eq_mul_inv,mul_comm]
    change ‖actualSpinOctahedralDifferenceVector (actualSpinAngularOctahedronWeights x.val)‖⁻¹ •
      actualSpinOctahedralDifferenceVector (actualSpinAngularOctahedronWeights x.val)=x.val
    rw [E,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),n,mul_one,inv_inv,smul_smul,
      mul_inv_cancel₀ rp.ne',one_smul]
  · intro v
    apply Subtype.ext
    funext i
    let x := actualSpinOctahedralDifferenceVector v.val
    let c := ‖x‖⁻¹
    have c0 : 0<c := inv_pos.mpr (norm_pos_iff.mpr
      (actual_spin_same_octahedral_difference_vector_is_nonzero_on_its_barycentric_complex v))
    obtain ⟨parts,one⟩ := actual_spin_one_barycentric_angular_point_reads_its_unique_signed_parts_and_actual_L1_radius_one v
    have R : actualSpinAngularL1 (c • x)=c := by
      rw [actual_spin_the_true_angular_L1_radius_scales_exactly_under_nonnegative_rescalings x c c0.le]
      change c*actualSpinAngularL1 (actualSpinOctahedralDifferenceVector v.val)=c
      rw [one,mul_one]
    have maxscale (u : ℝ) : max (c*u) 0=c*max u 0 := by
      by_cases u0 : 0≤u
      · rw [max_eq_left (mul_nonneg c0.le u0),max_eq_left u0]
      · have u1 := le_of_lt (lt_of_not_ge u0)
        rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos c0.le u1),max_eq_right u1,mul_zero]
    rcases i with ⟨i,j⟩
    cases j
    · change max (c*x i) 0/actualSpinAngularL1 (c • x)=v.val (i,false)
      rw [R,maxscale,(parts i).1,mul_div_cancel_left₀ _ c0.ne']
    · change max (-(c*x i)) 0/actualSpinAngularL1 (c • x)=v.val (i,true)
      rw [R,←mul_neg,maxscale,(parts i).2,mul_div_cancel_left₀ _ c0.ne']

def actualSpinTheOctahedronHomeomorphismOfTheSamePhysicalAngularSphere :
    ActualEndUnitSphere ≃ₜ actualSpinBarycentricUnderlying actualSpinOctahedralComplex where
  toFun := actualSpinPhysicalAngleToOctahedral
  invFun := actualSpinOctahedralToPhysicalAngle
  left_inv := actual_spin_the_real_unit_angle_and_barycentric_octahedron_are_inverse_as_the_same_physical_angular_marking.1
  right_inv := actual_spin_the_real_unit_angle_and_barycentric_octahedron_are_inverse_as_the_same_physical_angular_marking.2
  continuous_toFun := by
    have axis (i : Ix3) : Continuous (fun x : ActualEndUnitSphere=>x.val i) :=
      (restActualSpatialAxisRead i).continuous.comp continuous_subtype_val
    have L : Continuous (fun x : ActualEndUnitSphere=>actualSpinAngularL1 x.val) :=
      continuous_finset_sum _ (fun i _=>(axis i).abs)
    have rp (x : ActualEndUnitSphere) : actualSpinAngularL1 x.val≠0 := by
      have n : ‖x.val‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using x.property
      have x0 : x.val≠0 := fun h=>one_ne_zero (n.symm.trans (by rw [h,norm_zero]))
      exact (actual_spin_positive_angular_L1_radius_of_every_nonzero_original_spatial_point x.val x0).ne'
    have H : Continuous (fun x : ActualEndUnitSphere=>actualSpinAngularOctahedronWeights x.val) := by
      apply continuous_pi
      rintro ⟨i,k⟩
      cases k
      · exact ((axis i).max continuous_const).div L rp
      · exact (((axis i).neg).max continuous_const).div L rp
    exact H.subtype_mk _
  continuous_invFun := by
    have H : Continuous (actualSpinOctahedralDifferenceVector : (ActualSpinOctaVertex→ℝ)→SpaceModel) := by
      unfold actualSpinOctahedralDifferenceVector
      exact continuous_finset_sum _ (fun i _=>((continuous_apply (i,false)).sub
        (continuous_apply (i,true))).smul continuous_const)
    have inH : Continuous (fun v : actualSpinBarycentricUnderlying actualSpinOctahedralComplex=>
      actualSpinOctahedralDifferenceVector v.val) := H.comp continuous_subtype_val
    have nz (v : actualSpinBarycentricUnderlying actualSpinOctahedralComplex) :
        ‖actualSpinOctahedralDifferenceVector v.val‖≠0 :=
      norm_ne_zero_iff.mpr (actual_spin_same_octahedral_difference_vector_is_nonzero_on_its_barycentric_complex v)
    exact ((inH.norm.inv₀ nz).smul inH).subtype_mk _

#print axioms actualSpinTheOctahedronHomeomorphismOfTheSamePhysicalAngularSphere
end
end EMClassification.Tod3.SpinObstruction

