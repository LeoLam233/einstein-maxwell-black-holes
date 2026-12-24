import integration_tod3.RestActualHarmonicOrbitShiftExact
import integration_tod3.RestActualGraphLapseNativeTail
import integration_tod3.RestActualGraphLapseMassAngular

/-! The orbit inverse and f are the literal reads of one original
stationary harmonic metric. The spatial inverse formula is exact
and its differentiation requires only the same g⁻¹ jet. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford ChartCovariance StationaryRicci Recovery RestNewton
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restMassSameWrittenF {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (τ : ℝ) (x : SpaceModel) : ℝ := 1-C.state τ (.inl (0,0)) x

def restMassSameWrittenGamma {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (τ : ℝ) (x : SpaceModel) : Matrix Ix3 Ix3 ℝ :=
  restActualPhysicalOrbitMetric C.metric (restTimeWrittenSlice τ x)

theorem rest_mass_same_written_f_is_Killing_norm
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ : ℝ) (x : SpaceModel) :
    restMassSameWrittenF C τ x= -(C.metric (restTimeWrittenSlice τ x) 0 0) := by
  change 1-(C.metric (restTimeWrittenSlice τ x) 0 0-originalRestFlatMetric 0 0)=_
  rw [(rest_actual_flat_time0_and_mixed 0).1]
  ring

theorem rest_mass_same_written_f_and_first_derivative
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ : ℝ)
    (x : SpaceModel) (hx : restTimeWrittenSlice τ x∈V) :
    DifferentiableAt ℝ (restMassSameWrittenF C τ) x ∧ ∀ a : Ix3,
      normCutSpatialPartial (restMassSameWrittenF C τ) x a=
        -graphDir (endUnitAxis a) (C.state τ (.inl (0,0))) x := by
  let U := (restTimeWrittenSlice τ) ⁻¹' V
  have O := C.isOpen.preimage (rest_true_time_slice_continuous τ)
  have S : DifferentiableAt ℝ (C.state τ (.inl (0,0))) x :=
    (((rest_original_stationary_state_smooth C τ (.inl (0,0)) U (fun _ h=>h)) x hx).contDiffAt
      (O.mem_nhds hx)).differentiableAt (by simp)
  have D := (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).sub S.hasFDerivAt
  change HasFDerivAt (restMassSameWrittenF C τ) _ x at D
  refine ⟨D.differentiableAt,fun a=>?_⟩
  unfold normCutSpatialPartial graphDir
  rw [D.fderiv,zero_sub,neg_apply]

theorem rest_mass_same_orbit_inverse_is_spacetime_spatial_over_f
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ : ℝ)
    (x : SpaceModel) (hx : restTimeWrittenSlice τ x∈V) (a b : Ix3) :
    (restMassSameWrittenGamma C τ x)⁻¹ a b=
      ((C.metric (restTimeWrittenSlice τ x))⁻¹ a.succ b.succ)/(restMassSameWrittenF C τ x) := by
  let z := restTimeWrittenSlice τ x
  let f := -(C.metric z 0 0)
  let g := C.metric z
  let γ := restMassSameWrittenGamma C τ x
  let θ := restActualPhysicalOrbitShift C.metric z
  have P : 0<f := neg_pos.mpr (C.timelike z hx)
  have D := rest_actual_same_orbit_metric_determinant_positive C.metric z P (C.negativeDet z hx) (C.symmetric z)
  have E := rest_actual_orbit_block_is_the_same_physical_metric C.metric z (C.timelike z hx).ne (C.symmetric z)
  change g=normRestStationaryCovariant f γ θ at E
  have Q := (norm_actual_rest_stationary_spatial_inverse_slots f γ θ P.ne'
    (isUnit_iff_ne_zero.mpr D.ne')).1 a b
  change (normRestStationaryCovariant f γ θ)⁻¹ a.succ b.succ=f*(γ⁻¹ a b) at Q
  rw [←E] at Q
  change γ⁻¹ a b=g⁻¹ a.succ b.succ/restMassSameWrittenF C τ x
  rw [rest_mass_same_written_f_is_Killing_norm]
  change γ⁻¹ a b=g⁻¹ a.succ b.succ/f
  rw [Q]
  field_simp [P.ne']

theorem rest_mass_same_native_gamma_inverse_derivative
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ : ℝ)
    (x : SpaceModel) (hx : restTimeWrittenSlice τ x∈V) (i j a : Ix3) :
    let f := restMassSameWrittenF C τ
    let g := C.metric
    let z := restTimeWrittenSlice τ x
    let γ := restMassSameWrittenGamma C τ
    DifferentiableAt ℝ (fun y=>(γ y)⁻¹ i j) x ∧
      normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x a=
        restWrittenInverseFirst g z a.succ i.succ j.succ/f x-
          (g z)⁻¹ i.succ j.succ*normCutSpatialPartial f x a/(f x)^2 := by
  let f := restMassSameWrittenF C τ
  let g := C.metric
  let z := restTimeWrittenSlice τ x
  let γ := restMassSameWrittenGamma C τ
  let U := fun y=>((g (restTimeWrittenSlice τ y))⁻¹ i.succ j.succ)
  have ev : ∀ᶠ y in 𝓝 x,restTimeWrittenSlice τ y∈V :=
    (C.isOpen.preimage (rest_true_time_slice_continuous τ)).mem_nhds hx
  have loc : (fun y=>(γ y)⁻¹ i j)=ᶠ[𝓝 x](fun y=>U y/f y) :=
    ev.mono (fun y hy=>rest_mass_same_orbit_inverse_is_spacetime_spatial_over_f C τ y hy i j)
  have Ce := actualMatrix_inverse_coefficient_contDiffOn V g C.metricSmooth
    (fun y hy=>(C.negativeDet y hy).ne) i.succ j.succ
  have Ud := ((Ce z hx).contDiffAt (C.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have T : ContDiff ℝ ∞ (restTimeWrittenSlice τ) := contDiff_const.add restSpatialToSpaceTime.contDiff
  have Uc : DifferentiableAt ℝ U x := by
    change DifferentiableAt ℝ ((fun y=>((g y)⁻¹ i.succ j.succ)) ∘ restTimeWrittenSlice τ) x
    exact Ud.comp x (T.differentiable (by simp) x)
  have fD := (rest_mass_same_written_f_and_first_derivative C τ x hx).1
  have f0 : f x≠0 := by
    change restMassSameWrittenF C τ x≠0
    rw [rest_mass_same_written_f_is_Killing_norm]
    exact neg_ne_zero.mpr (C.timelike z hx).ne
  have D : DifferentiableAt ℝ (fun y=>U y/f y) x := by
    simp only [div_eq_mul_inv]
    exact Uc.mul ((differentiableAt_inv f0).comp x fD)
  refine ⟨D.congr_of_eventuallyEq loc,?_⟩
  have U' := rest_actual_on_same_slice_spatial_derivative (fun y=>((g y)⁻¹ i.succ j.succ)) τ x Ud a
  change normCutSpatialPartial U x a=restWrittenInverseFirst g z a.succ i.succ j.succ at U'
  rw [←U']
  have H : normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x a=
      normCutSpatialPartial (fun y=>U y/f y) x a := by
    unfold normCutSpatialPartial
    rw [loc.fderiv_eq]
  rw [H]
  let ℓ := normCutLine x (endUnitAxis a)
  have t0 : ℓ 0=x := by simp [ℓ,normCutLine]
  have F0 : f (ℓ 0)≠0 := by rwa [t0]
  have UL : HasDerivAt (fun t=>U (ℓ t)) (normCutSpatialPartial U x a) 0 :=
    norm_cut_line_derivative U (A:=endUnitAxis a) Uc
  have FL : HasDerivAt (fun t=>f (ℓ t)) (normCutSpatialPartial f x a) 0 :=
    norm_cut_line_derivative f (A:=endUnitAxis a) fD
  have P := norm_cut_line_derivative (fun y=>U y/f y) (A:=endUnitAxis a) D
  have Q := P.unique (UL.div FL F0)
  change normCutSpatialPartial (fun y=>U y/f y) x a=
    (normCutSpatialPartial U x a*f (ℓ 0)-U (ℓ 0)*normCutSpatialPartial f x a)/(f (ℓ 0))^2 at Q
  rw [t0] at Q
  rw [Q]
  change _=normCutSpatialPartial U x a/f x-U x*normCutSpatialPartial f x a/(f x)^2
  field_simp [f0]

#print axioms rest_mass_same_written_f_and_first_derivative
#print axioms rest_mass_same_orbit_inverse_is_spacetime_spatial_over_f
#print axioms rest_mass_same_native_gamma_inverse_derivative
end
end EMClassification.Tod3.RestHarmonic
