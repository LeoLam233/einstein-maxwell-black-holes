import TOD2_REALIZATION_MP_ACTUAL_NATIVE_ANGULAR_COULOMB_DENSITY_R10
import TOD2_REALIZATION_ACTUAL_ANGULAR_CLOSED_FORM_RECTANGLE_STOKES_R10

/-! C30R's literal nested polar flux for one actual Coulomb pole.
Moving its sphere center within the pole or contracting the sphere
away from the pole are exact closed-form homotopies. -/
namespace EMClassification.MPCenters
open Set Filter Function MeasureTheory Metric Tod3.Recovery Tod3.ChartCovariance ConverseGlue Tod4
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

def actualMPNativeAngularPolarFlux (u:SpaceModel→ℝ) (c:SpaceModel) (r:ℝ) : ℝ :=
  (4*Real.pi)⁻¹ * (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,
    -r^2*Real.sin θ * fderiv ℝ u (c+r • angularDirection θ φ) (angularDirection θ φ))

theorem mp_actual_native_one_pole_polar_flux_same_under_avoiding_homotopy
    (p:SpaceModel) (ε:ℝ) (e:0<ε) (b:ℝ→SpaceModel) (r:ℝ→ℝ)
    (Bs:ContDiff ℝ ∞ b) (Rs:ContDiff ℝ ∞ r) (a d:ℝ) (A:a≤d)
    (E:∀s∈Icc a d,∀θ φ,ε<‖b s+r s • angularDirection θ φ-p‖) :
    actualMPNativeAngularPolarFlux (actualMPGreenKernel p) (b d) (r d)=
      actualMPNativeAngularPolarFlux (actualMPGreenKernel p) (b a) (r a) := by
  let u:=actualSmoothSingleMPCoulomb p ε
  let f:=actualSphereHomotopyWrittenMap b r
  let B:=actualSpatialPotentialFluxTwo u
  have U : ContDiff ℝ ∞ u:=(mp_actual_same_single_pole_smooth_cutoff_off_center p ε e).1
  obtain ⟨BC,Alt,Cl⟩:=mp_actual_spatial_potential_flux_two_smooth_and_closed_where_harmonic u U
  have S:=mp_actual_angular_azimuth_seam_and_poles_cancel B b r Bs Rs
  have H := original_actual_closed_two_form_flux_same_at_homotopy_ends B f
    (original_actual_angular_homotopy_is_smooth b r Bs Rs) BC Alt a d A
    (fun θ _ φ _ s X i j k=>by
      apply Cl _ _ i j k
      change actualMPWrittenLaplacian u
        (actualSingleCoulombSpatialProjection (actualSphereHomotopySpatialInclusion
          (b s+r s • angularDirection θ φ)))=0
      rw [mp_actual_angular_spatial_coordinate_projection_is_original]
      exact (mp_actual_same_single_pole_regularized_is_original_in_whole_outer_germ p ε e _ (E s X θ φ)).2)
    S.1 S.2
  have M (s:ℝ) (X:s∈Icc a d) (θ φ:ℝ) :
      actualCoordinatePull f B (actualAngularParameters θ φ s) 1 2 =
        -(r s)^2*Real.sin θ*fderiv ℝ (actualMPGreenKernel p)
          (b s+r s • angularDirection θ φ) (angularDirection θ φ) := by
    rw [mp_actual_angular_potential_pulled_two_has_original_signed_radial_density u b r Bs Rs]
    let x:=b s+r s • angularDirection θ φ
    let v:=angularDirection θ φ
    have P : ∀i,normCutSpatialPartial u x i=normCutSpatialPartial (actualMPGreenKernel p) x i:=
      (mp_actual_same_single_pole_regularized_is_original_in_whole_outer_germ p ε e x (E s X θ φ)).1
    have C : fderiv ℝ u x v=fderiv ℝ (actualMPGreenKernel p) x v:=
      (actual_MP_cartesian_radial_derivative u x v).symm.trans
        ((Finset.sum_congr rfl (fun i _=>congrArg (· * v i) (P i))).trans
          (actual_MP_cartesian_radial_derivative (actualMPGreenKernel p) x v))
    exact congrArg (fun y:ℝ=>-(r s)^2*Real.sin θ*y) C
  have Ma : a∈Icc a d:=⟨le_rfl,A⟩
  have Md : d∈Icc a d:=⟨A,le_rfl⟩
  simp only [M a Ma,M d Md] at H
  unfold actualMPNativeAngularPolarFlux
  exact congrArg (fun x:ℝ=>(4*Real.pi)⁻¹*x) H

theorem mp_actual_native_centered_one_pole_polar_flux_is_one
    (p:SpaceModel) (r:ℝ) (R:0<r) :
    actualMPNativeAngularPolarFlux (actualMPGreenKernel p) p r=1 := by
  have Z (θ φ:ℝ) :
      fderiv ℝ (actualMPGreenKernel p) (p+r • angularDirection θ φ) (angularDirection θ φ)= -(r^2)⁻¹:=by
    let n:=angularDirection θ φ
    let om : GraphUnitSphere :=⟨n,by rw [mem_sphere,dist_zero_right,original_actual_angular_direction_is_unit]⟩
    let f:=fun t:ℝ=>actualMPGreenSpherePoint p t om
    have P : f r≠p := by
      intro h
      have L:=actual_MP_sphere_ray_dist p r om
      change dist (f r) p=|r| at L
      rw [h,dist_self,abs_of_pos R] at L
      exact R.ne' L.symm
    have V : HasDerivAt f n r:=by
      simpa only [f,actualMPGreenSpherePoint,id_eq,one_smul] using
        ((hasDerivAt_id r).smul_const n).const_add p
    have W := ((actual_MP_kernel_local_contDiff p _ P).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r V
    exact W.deriv.symm.trans (actual_MP_Green_kernel_radial_derivative p r om R)
  unfold actualMPNativeAngularPolarFlux
  simp_rw [Z,show ∀θ,-r^2*Real.sin θ*(-(r^2)⁻¹)=Real.sin θ from by
    intro θ
    field_simp [R.ne']]
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have HS : (∫ θ in (0:ℝ)..Real.pi,Real.sin θ)=2:=by
    have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=(0:ℝ)) (b:=Real.pi) (fun x _=>by simpa only [neg_neg] using (Real.hasDerivAt_cos x).neg)
      (Real.continuous_sin.intervalIntegrable 0 Real.pi)
    have D : (-Real.cos) Real.pi - (-Real.cos) 0=2:=by
      change -Real.cos Real.pi-(-Real.cos 0)=2
      norm_num [Real.cos_pi,Real.cos_zero]
    exact H.trans D
  rw [intervalIntegral.integral_const_mul,HS]
  field_simp [Real.pi_ne_zero]
  norm_num

theorem mp_actual_native_angular_one_pole_flux_reads_inside_outside
    (p c:SpaceModel) (r:ℝ) (R:0<r) (N:r≠‖c-p‖) :
    actualMPNativeAngularPolarFlux (actualMPGreenKernel p) c r =
      if ‖c-p‖<r then 1 else 0 := by
  by_cases h:‖c-p‖<r
  · rw [ite_eq_left h]
    let b:=fun s:ℝ=>p+s • (c-p)
    let ρ:=fun _ :ℝ=>r
    let ε:=(r-‖c-p‖)/2
    have e:0<ε:=half_pos (sub_pos.mpr h)
    have Shape (s:ℝ) (S:s∈Icc (0:ℝ) 1) (θ φ:ℝ):
        ε<‖b s+ρ s • angularDirection θ φ-p‖:=by
      let n:=angularDirection θ φ
      have A : ‖r • n‖=r:=by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos R,original_actual_angular_direction_is_unit,mul_one]
      have C : ‖s • (c-p)‖≤‖c-p‖:=by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg S.1]
        exact mul_le_of_le_one_left (norm_nonneg _) S.2
      have H := norm_sub_le (b s+ρ s • n-p) (s • (c-p))
      have J:(b s+ρ s • n-p)-(s • (c-p))=r • n:=by dsimp only [b,ρ]; abel
      rw [J,A] at H
      dsimp only [ε]
      linarith only [H,C,h]
    have Eq := mp_actual_native_one_pole_polar_flux_same_under_avoiding_homotopy p ε e b ρ
      (contDiff_const.add (contDiff_id.smul contDiff_const)) contDiff_const 0 1 zero_le_one Shape
    have A₀:b 0=p:=by simp [b]
    have A₁:b 1=c:=by
      change p+(1:ℝ) • (c-p)=c
      rw [one_smul]
      abel
    have L : actualMPNativeAngularPolarFlux (actualMPGreenKernel p) c r=
        actualMPNativeAngularPolarFlux (actualMPGreenKernel p) p r:=by
      simpa only [A₀,A₁,ρ] using Eq
    exact L.trans (mp_actual_native_centered_one_pole_polar_flux_is_one p r R)
  · rw [ite_eq_right h]
    have h₀:r<‖c-p‖:=lt_of_le_of_ne (le_of_not_gt h) N
    let b:=fun _ :ℝ=>c
    let ρ:=fun s:ℝ=>s*r
    let ε:=(‖c-p‖-r)/2
    have e:0<ε:=half_pos (sub_pos.mpr h₀)
    have Shape (s:ℝ) (S:s∈Icc (0:ℝ) 1) (θ φ:ℝ):
        ε<‖b s+ρ s • angularDirection θ φ-p‖:=by
      let n:=angularDirection θ φ
      have A : ‖ρ s • n‖≤r:=by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg S.1 R.le),
          original_actual_angular_direction_is_unit,mul_one]
        exact mul_le_of_le_one_left R.le S.2
      have H := norm_sub_le (b s+ρ s • n-p) (ρ s • n)
      have J:(b s+ρ s • n-p)-(ρ s • n)=c-p:=by dsimp only [b]; abel
      rw [J] at H
      dsimp only [ε]
      linarith only [H,A,h₀]
    have Eq := mp_actual_native_one_pole_polar_flux_same_under_avoiding_homotopy p ε e b ρ
      contDiff_const (contDiff_id.mul contDiff_const) 0 1 zero_le_one Shape
    simpa [b,ρ,actualMPNativeAngularPolarFlux] using Eq

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_native_one_pole_polar_flux_same_under_avoiding_homotopy
#print axioms EMClassification.MPCenters.mp_actual_native_centered_one_pole_polar_flux_is_one
#print axioms EMClassification.MPCenters.mp_actual_native_angular_one_pole_flux_reads_inside_outside
