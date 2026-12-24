import integration_tod3.RestActualOriginalOrbitGammaTail
import TOD2_NORM_ACTUAL_HARMONIC_WAVE_FROM_STATIONARY_BLOCK_R5

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford ChartCovariance StationaryRicci
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_orbit_block_is_the_same_physical_metric
    (g : Cov2) (z : SpaceTimeModel) (f0 : g z 0 0≠0)
    (sym : (g z).transpose=g z) :
    g z=normRestStationaryCovariant (-(g z 0 0)) (restActualPhysicalOrbitMetric g z)
      (restActualPhysicalOrbitShift g z) := by
  let f := -(g z 0 0)
  let γ := restActualPhysicalOrbitMetric g z
  let θ := restActualPhysicalOrbitShift g z
  have fN : f≠0 := neg_ne_zero.mpr f0
  have h (i : Ix3) : f*θ i= -(g z 0 i.succ) := by
    change f*(-(g z 0 i.succ)/f)=_
    field_simp [fN]
  have d (i j : Ix3) : γ i j/f-f*θ i*θ j=g z i.succ j.succ := by
    change (f*g z i.succ j.succ+g z 0 i.succ*g z 0 j.succ)/f-
      f*(-g z 0 i.succ/f)*(-g z 0 j.succ/f)=_
    field_simp [fN]
    ring
  ext i j
  refine Fin.cases ?_ (fun a=>?_) i
  · refine Fin.cases ?_ (fun b=>?_) j
    · change g z 0 0=normRestStationaryCovariant f γ θ 0 0
      simp [normRestStationaryCovariant,normRestStationaryShear,normRestStationaryDiagonal,
        Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,f]
    · change g z 0 b.succ=normRestStationaryCovariant f γ θ 0 b.succ
      simp only [normRestStationaryCovariant,normRestStationaryShear,normRestStationaryDiagonal,
        Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,
        one_mul,zero_mul,Finset.sum_const_zero,add_zero]
      rw [neg_mul,h,neg_neg]
  · refine Fin.cases ?_ (fun b=>?_) j
    · change g z a.succ 0=normRestStationaryCovariant f γ θ a.succ 0
      rw [show g z a.succ 0=g z 0 a.succ from congrArg (fun M : Mat=>M 0 a.succ) sym]
      simp only [normRestStationaryCovariant,normRestStationaryShear,normRestStationaryDiagonal,
        Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,
        mul_zero,Finset.sum_const_zero,zero_add,add_zero,mul_one]
      rw [mul_comm (θ a) (-f),neg_mul,h,neg_neg]
    · change g z a.succ b.succ=normRestStationaryCovariant f γ θ a.succ b.succ
      simp [normRestStationaryCovariant,normRestStationaryShear,normRestStationaryDiagonal,
        Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,Matrix.one_apply]
      linarith only [d a b]

theorem rest_actual_same_orbit_metric_determinant_positive
    (g : Cov2) (z : SpaceTimeModel) (f0 : 0< -(g z 0 0))
    (neg : (g z).det<0) (sym : (g z).transpose=g z) :
    0<(restActualPhysicalOrbitMetric g z).det := by
  let f := -(g z 0 0)
  let γ := restActualPhysicalOrbitMetric g z
  let θ := restActualPhysicalOrbitShift g z
  have eq : g z=normRestStationaryCovariant f γ θ :=
    rest_actual_orbit_block_is_the_same_physical_metric g z (neg_ne_zero.mp f0.ne') sym
  have E : (g z).det= -f*((f⁻¹)^3*γ.det) := by
    rw [eq]
    unfold normRestStationaryCovariant
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,norm_rest_actual_shear_det,
      norm_rest_actual_stationary_diag_det,one_mul,mul_one]
  have fN : f≠0 := f0.ne'
  have H : γ.det=-(g z).det*f^2 := by
    rw [E]
    field_simp [fN]

  rw [H]
  exact mul_pos (neg_pos.mpr neg) (sq_pos_of_pos f0)

theorem rest_actual_exact_harmonic_time_removes_actual_orbit_shift_divergence
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (z : SpaceTimeModel) (hz : z∈V) :
    normActualRestShiftDivergence (restActualPhysicalOrbitMetric C.metric)
      (restActualPhysicalOrbitShift C.metric) z=0 := by
  let g := C.metric
  let γ := restActualPhysicalOrbitMetric g
  let θ := restActualPhysicalOrbitShift g
  have h (i : Ix3) : (fun y=>originalHarmonicDensityInverse g y i.succ 0)=ᶠ[𝓝 z]
      (fun y=> -(Real.sqrt (γ y).det*(∑ j : Ix3,(γ y)⁻¹ i j*θ y j))) := by
    filter_upwards [C.isOpen.eventually_mem hz] with y hy
    let f := -(g y 0 0)
    have f0 : 0<f := neg_pos.mpr (C.timelike y hy)
    have d0 : 0<(γ y).det := rest_actual_same_orbit_metric_determinant_positive g y f0
      (C.negativeDet y hy) (C.symmetric y)
    have E : g y=normRestStationaryCovariant f (γ y) (θ y) :=
      rest_actual_orbit_block_is_the_same_physical_metric g y (C.timelike y hy).ne (C.symmetric y)
    have B := (norm_actual_original_harmonic_density_columns f (γ y) (θ y) f0 d0).2 i
    change Real.sqrt (-(normRestStationaryCovariant f (γ y) (θ y)).det)*
      (normRestStationaryCovariant f (γ y) (θ y))⁻¹ i.succ 0=_ at B
    rw [←E] at B
    unfold originalHarmonicDensityInverse chartVolumeDensity
    change Real.sqrt (|(g y).det|)*(g y)⁻¹ i.succ 0=_
    rw [abs_of_neg (C.negativeDet y hy)]
    simpa only [neg_mul] using B
  have diff (i : Ix3) : chartPartial (fun y=>originalHarmonicDensityInverse g y i.succ 0) z i.succ=
      -chartPartial (fun y=>Real.sqrt (γ y).det*(∑ j : Ix3,(γ y)⁻¹ i j*θ y j)) z i.succ := by
    change fderiv ℝ (fun y=>originalHarmonicDensityInverse g y i.succ 0) z (eAxis i.succ)=_
    rw [(h i).fderiv_eq]
    change (fderiv ℝ (-(fun y=>Real.sqrt (γ y).det*(∑ j : Ix3,(γ y)⁻¹ i j*θ y j))) z)
      (eAxis i.succ)=_
    rw [fderiv_neg,neg_apply]
    rfl
  have A := rest_actual_true_spatial_harmonic_density_on_original_stationary_chart C z hz 0
  change (∑ i : Ix3,chartPartial (fun y=>originalHarmonicDensityInverse g y i.succ 0) z i.succ)=0 at A
  simp_rw [diff] at A
  rw [Finset.sum_neg_distrib] at A
  unfold normActualRestShiftDivergence
  change (Real.sqrt (γ z).det)⁻¹*
    (∑ i : Ix3,chartPartial (fun y=>Real.sqrt (γ y).det*(∑ j : Ix3,(γ y)⁻¹ i j*θ y j)) z i.succ)=0
  rw [neg_eq_zero.mp A,mul_zero]

#print axioms rest_actual_orbit_block_is_the_same_physical_metric
#print axioms rest_actual_exact_harmonic_time_removes_actual_orbit_shift_divergence
end
end EMClassification.Tod3.RestHarmonic
