import TOD2_REALIZATION_MP_ACTUAL_ONE_COULOMB_LITERAL_POLAR_FLUX_R11
import TOD2_REALIZATION_MP_ACTUAL_EUCLIDEAN_FINITE_POLE_HARMONICITY_R3

/-! Finite linearity of the literal physical polar integral. Every
off-sphere pole admits a smooth representative in an open
neighborhood of the whole sphere; the zero and unit charges
from the original one-pole flux therefore sum without limits. -/
namespace EMClassification.MPCenters
open Set Filter Function MeasureTheory Metric Tod3.Recovery Tod3.SpinClifford ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2020000
variable {k:ℕ}

theorem mp_actual_true_angular_sphere_distance_to_off_sphere_pole
    (p c:SpaceModel) (r:ℝ) (R:0≤r) (θ φ:ℝ) :
    |‖c-p‖-r|≤‖c+r • angularDirection θ φ-p‖ := by
  let n:=angularDirection θ φ
  have N : ‖r • n‖=r:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg R,original_actual_angular_direction_is_unit,mul_one]
  have A:=norm_sub_le (c+r • n-p) (r • n)
  rw [show (c+r • n-p)-(r • n)=c-p from by abel,N] at A
  have B:=norm_sub_le (c+r • n-p) (c-p)
  rw [show (c+r • n-p)-(c-p)=r • n from by abel,N] at B
  exact abs_le.mpr ⟨by linarith only [B],by linarith only [A]⟩

theorem mp_actual_native_polar_flux_finite_sum_exact
    (P:MPCenters k) (c:SpaceModel) (r:ℝ) (R:0<r)
    (away:∀i,r≠‖c-P.mpActualEuclideanCenter i‖) :
    actualMPNativeAngularPolarFlux P.mpActualSameEuclideanHarmonicDeviation c r=
      ∑i:Fin k,if ‖c-P.mpActualEuclideanCenter i‖<r then P.mass i else 0 := by
  classical
  let V:=P.mpActualSameEuclideanHarmonicDeviation
  let p:=P.mpActualEuclideanCenter
  let ε:=fun i:Fin k=>|‖c-p i‖-r|/2
  let u:=fun i:Fin k=>actualSmoothSingleMPCoulomb (p i) (ε i)
  have e (i:Fin k):0<ε i:=half_pos (abs_pos.mpr (sub_ne_zero.mpr (away i).symm))
  have sep (i:Fin k) (θ φ:ℝ) : ε i<‖c+r • angularDirection θ φ-p i‖:=
    (half_lt_self (abs_pos.mpr (sub_ne_zero.mpr (away i).symm))).trans_le
      (mp_actual_true_angular_sphere_distance_to_off_sphere_pole (p i) c r R.le θ φ)
  have Us (i:Fin k):ContDiff ℝ ∞ (u i):=
    (mp_actual_same_single_pole_smooth_cutoff_off_center (p i) (ε i) (e i)).1
  let n:=fun θφ:ℝ×ℝ=>angularDirection θφ.1 θφ.2
  let x:=fun θφ:ℝ×ℝ=>c+r • n θφ
  let b:=fun i:Fin k=>fun z:ℝ×ℝ=> -r^2*Real.sin z.1*fderiv ℝ (u i) (x z) (n z)
  have nC : Continuous n:=by
    let L : Spatial≃L[ℝ]SpaceModel:=(WithLp.linearEquiv 2 ℝ Spatial).symm.toContinuousLinearEquiv
    apply L.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
    · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)
    · exact Real.continuous_cos.comp continuous_fst
  have xC:Continuous x:=continuous_const.add (nC.const_smul r)
  have bC (i:Fin k):Continuous (b i):=
    (continuous_const.mul (Real.continuous_sin.comp continuous_fst)).mul
      (((((Us i).fderiv_right (m:=0) (by simp)).continuous).comp xC).clm_apply nC)
  have READ (i:Fin k) (z:ℝ×ℝ) : b i z= -r^2*Real.sin z.1 *
      fderiv ℝ (actualMPGreenKernel (p i)) (x z) (n z) := by
    have A : ∀j,normCutSpatialPartial (u i) (x z) j=normCutSpatialPartial (actualMPGreenKernel (p i)) (x z) j:=
      (mp_actual_same_single_pole_regularized_is_original_in_whole_outer_germ (p i) (ε i) (e i)
        (x z) (sep i z.1 z.2)).1
    have D : fderiv ℝ (u i) (x z) (n z)=fderiv ℝ (actualMPGreenKernel (p i)) (x z) (n z):=
      (actual_MP_cartesian_radial_derivative (u i) (x z) (n z)).symm.trans
        ((Finset.sum_congr rfl (fun j _=>congrArg (· * (n z) j) (A j))).trans
          (actual_MP_cartesian_radial_derivative (actualMPGreenKernel (p i)) (x z) (n z)))
    exact congrArg (fun u:ℝ=>-r^2*Real.sin z.1*u) D
  have Sum (z:ℝ×ℝ) : -r^2*Real.sin z.1*fderiv ℝ V (x z) (n z)=
      ∑i:Fin k,P.mass i*b i z := by
    have D (i:Fin k):DifferentiableAt ℝ (actualMPGreenKernel (p i)) (x z):=
      (actual_MP_kernel_local_contDiff (p i) (x z)
        (fun h=>by have X:=sep i z.1 z.2; change ε i<‖x z-p i‖ at X
                   rw [h,sub_self,norm_zero] at X
                   exact (not_lt_of_ge (e i).le) X)).differentiableAt (by simp)
    have H:HasFDerivAt V
        (∑i:Fin k,P.mass i • fderiv ℝ (actualMPGreenKernel (p i)) (x z)) (x z):=
      HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _=>(D i).hasFDerivAt.const_mul (P.mass i))
    rw [H.fderiv,sum_apply,Finset.mul_sum]
    simp_rw [smul_apply,smul_eq_mul,READ]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  let μ:=(actualSpinRectMeasure 0 Real.pi).prod (actualSpinRectMeasure 0 (2*Real.pi))
  let B:=fun z:ℝ×ℝ=>∑i:Fin k,P.mass i*b i z
  have C : Continuous B:=continuous_finsetSum _ (fun i _=>continuous_const.mul (bC i))
  have I (i:Fin k) : Integrable (b i) μ:=actual_cube_face_integrable_continuous _ (bC i) _ _ _ _
  change (4*Real.pi)⁻¹*(∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,
    -r^2*Real.sin θ*fderiv ℝ V (x (θ,φ)) (n (θ,φ)))=_
  have I₀ : (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,
      -r^2*Real.sin θ*fderiv ℝ V (x (θ,φ)) (n (θ,φ)))=
        ∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,B (θ,φ):=
    intervalIntegral.integral_congr (fun θ _=>intervalIntegral.integral_congr (fun φ _=>Sum (θ,φ)))
  rw [I₀,←original_actual_measured_angular_rectangle_is_nested_integral B C]
  unfold B
  rw [integral_finsetSum _ (fun i _=>(I i).const_mul (P.mass i)),Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _=>?_ )
  rw [integral_const_mul,original_actual_measured_angular_rectangle_is_nested_integral (b i) (bC i)]
  have H := mp_actual_native_angular_one_pole_flux_reads_inside_outside (p i) c r R (away i)
  unfold actualMPNativeAngularPolarFlux at H
  have I₁:(∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,b i (θ,φ))=
      ∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,
        -r^2*Real.sin θ*fderiv ℝ (actualMPGreenKernel (p i)) (x (θ,φ)) (n (θ,φ)):=
    intervalIntegral.integral_congr (fun θ _=>intervalIntegral.integral_congr (fun φ _=>READ i (θ,φ)))
  rw [I₁,mul_left_comm]
  change P.mass i*actualMPNativeAngularPolarFlux (actualMPGreenKernel (p i)) c r=_
  rw [show actualMPNativeAngularPolarFlux (actualMPGreenKernel (p i)) c r=_ from H]
  by_cases h:‖c-p i‖<r <;> simp [h,p]

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_true_angular_sphere_distance_to_off_sphere_pole
#print axioms EMClassification.MPCenters.mp_actual_native_polar_flux_finite_sum_exact
