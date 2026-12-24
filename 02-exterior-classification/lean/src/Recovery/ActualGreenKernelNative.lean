import integration_tod3.RecoveryActualGreenWeakCurrent

/-! The literal Coulomb kernel in the actual developed Cartesian
coordinates is harmonic off its center and gives exactly the radial
current previously used for the shrinking and outer spheres. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory Tod4 SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_MP_kernel_same_shifted_Newton (a x : SpaceModel) (hx : x≠a) :
    actualMPGreenKernel a x=(-4*Real.pi)*graphNewtonPotential (x-a) := by
  have p : 0<‖x-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have h : (‖x-a‖^2)^(-(1/2):ℝ)=‖x-a‖⁻¹ := by
    rw [←Real.rpow_natCast,←Real.rpow_mul p.le]
    change ‖x-a‖^((2:ℝ)*(-(1/2)))=‖x-a‖⁻¹
    rw [show (2:ℝ)*(-(1/2))= -1 by norm_num,Real.rpow_neg p.le,Real.rpow_one]
  unfold actualMPGreenKernel graphNewtonPotential graphNewtonScale
  rw [graphNewtonQ_norm,h]
  field_simp [Real.pi_ne_zero]

theorem actual_MP_kernel_local_contDiff (a x : SpaceModel) (hx : x≠a) :
    ContDiffAt ℝ ∞ (actualMPGreenKernel a) x := by
  let f : SpaceModel→SpaceModel := fun y=>y-a
  have pf : ContDiff ℝ ∞ f := contDiff_id.sub contDiff_const
  have normD : ContDiffAt ℝ ∞ (fun y=>‖y‖) (f x) :=
    contDiffAt_norm ℝ (sub_ne_zero.mpr hx)
  have H : ContDiffAt ℝ ∞ (fun y=>‖f y‖) x := normD.comp x pf.contDiffAt
  exact H.inv (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))

theorem actual_MP_kernel_shifted_Cartesian_derivative (a x : SpaceModel) (hx : x≠a) (i : Ix3) :
    normCutSpatialPartial (actualMPGreenKernel a) x i =
      (-4*Real.pi)*graphNewtonGradient (x-a) i := by
  have p := sub_ne_zero.mpr hx
  let f : SpaceModel→SpaceModel := fun y=>y-a
  have F : HasFDerivAt f (ContinuousLinearMap.id ℝ SpaceModel) x := by
    simpa only [id_eq] using (hasFDerivAt_id (𝕜:=ℝ) x).sub_const a
  have G := ((actualGraphNewtonQ_rpow (f x) (endUnitAxis i) (-(1/2):ℝ) p).const_mul
    (-graphNewtonScale)).differentiableAt
  change DifferentiableAt ℝ graphNewtonPotential (f x) at G
  have D := (((G.hasFDerivAt.comp x F)).const_mul (-4*Real.pi)).fderiv
  have E : actualMPGreenKernel a=ᶠ[𝓝 x](fun y=>(-4*Real.pi)*graphNewtonPotential (f y)) :=
    (isClosed_singleton.isOpen_compl.eventually_mem (show x∈{a}ᶜ from hx)).mono
      (fun y hy=>actual_MP_kernel_same_shifted_Newton a y hy)
  unfold normCutSpatialPartial
  change fderiv ℝ (fun y=>(-4*Real.pi)*graphNewtonPotential (f y)) x=_ at D
  rw [E.fderiv_eq,D]
  simp only [smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
  exact congrArg (fun v : ℝ=>(-4*Real.pi)*v) (actualGraphNewtonPotential_first (x-a) i p)

theorem actual_MP_kernel_is_native_harmonic_off_center (a x : SpaceModel) (hx : x≠a) :
    actualMPWrittenLaplacian (actualMPGreenKernel a) x=0 := by
  have p := sub_ne_zero.mpr hx
  let f : SpaceModel→SpaceModel := fun y=>y-a
  have F : HasFDerivAt f (ContinuousLinearMap.id ℝ SpaceModel) x := by
    simpa only [id_eq] using (hasFDerivAt_id (𝕜:=ℝ) x).sub_const a
  have E (i : Ix3) : (fun y=>normCutSpatialPartial (actualMPGreenKernel a) y i)=ᶠ[𝓝 x]
      (fun y=>(-4*Real.pi)*graphNewtonGradient (f y) i) :=
    (isClosed_singleton.isOpen_compl.eventually_mem (show x∈{a}ᶜ from hx)).mono
      (fun y hy=>actual_MP_kernel_shifted_Cartesian_derivative a y hy i)
  have X (i : Ix3) : normCutSpatialPartial (fun y=>normCutSpatialPartial (actualMPGreenKernel a) y i) x i=
      (-4*Real.pi)*graphNewtonHessian (x-a) i i := by
    let L : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
    have G := ((actualGraphNewtonQ_rpow (f x) (endUnitAxis i) (-(3/2):ℝ) p).const_mul
      graphNewtonScale).mul L.hasFDerivAt
    have D := (G.differentiableAt.hasFDerivAt.comp x F).const_mul (-4*Real.pi)
    change HasFDerivAt (fun y=>(-4*Real.pi)*graphNewtonGradient (f y) i) _ x at D
    change fderiv ℝ (fun y=>normCutSpatialPartial (actualMPGreenKernel a) y i) x (endUnitAxis i)=_
    rw [(E i).fderiv_eq,D.fderiv]
    simp only [smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
    exact congrArg (fun v : ℝ=>(-4*Real.pi)*v) (actualGraphNewtonGradient_second (x-a) i i p)
  simp only [actualMPWrittenLaplacian,X,←Finset.mul_sum,graphNewtonHessian_trace_off_center (x-a) p,mul_zero]

theorem actual_MP_cartesian_radial_derivative
    (V : SpaceModel→ℝ) (x w : SpaceModel) :
    (∑ i : Ix3,normCutSpatialPartial V x i*w i)=fderiv ℝ V x w := by
  let L := fderiv ℝ V x
  have H := congrArg L (sum_smul_endUnitAxis w)
  rw [map_sum] at H
  simp only [map_smul,smul_eq_mul] at H
  exact (Finset.sum_congr rfl (fun i _=>mul_comm _ _)).trans H

theorem actual_MP_current_radial_face_is_original_density
    (V : SpaceModel→ℝ) (a : SpaceModel) (r : ℝ) (ang : GraphUnitSphere) (rp : 0<r) :
    let y := actualMPGreenSpherePoint a r ang
    r^2*(∑ i : Ix3,actualMPWrittenGreenCurrent (actualMPGreenKernel a) V i y * ang.val i)=
      actualMPGreenSphereDensity V a r ang := by
  dsimp only
  let y := actualMPGreenSpherePoint a r ang
  have hy : y≠a := by
    have D := actual_MP_sphere_ray_dist a r ang
    intro eq
    change dist y a=|r| at D
    rw [eq,dist_self,abs_of_pos rp] at D
    exact rp.ne' D.symm
  have F (t : ℝ) : HasDerivAt (fun s=>actualMPGreenSpherePoint a s ang) ang.val t := by
    have d := (hasDerivAt_const t a).add ((hasDerivAt_id t).smul_const ang.val)
    have g : (fun _ : ℝ=>a)+(fun s=>id s • ang.val)=(fun s=>actualMPGreenSpherePoint a s ang) := rfl
    rwa [g,one_smul,zero_add] at d
  have C := ((actual_MP_kernel_local_contDiff a y hy).differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt (actualMPGreenKernel a) (fderiv ℝ (actualMPGreenKernel a) y) y at C
  have d := (C.comp_hasDerivAt r (F r)).deriv
  have L : (∑ i : Ix3,actualMPWrittenGreenCurrent (actualMPGreenKernel a) V i y*ang.val i)=
      actualMPGreenKernel a y*fderiv ℝ V y ang.val-
        V y*fderiv ℝ (actualMPGreenKernel a) y ang.val := by
    simp only [actualMPWrittenGreenCurrent,sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum,
      actual_MP_cartesian_radial_derivative]
  rw [L,←d]
  exact actual_MP_Green_sphere_face_density V a r ang rp

#print axioms actual_MP_kernel_same_shifted_Newton
#print axioms actual_MP_kernel_is_native_harmonic_off_center
#print axioms actual_MP_current_radial_face_is_original_density
end
end EMClassification.Tod3.Recovery
