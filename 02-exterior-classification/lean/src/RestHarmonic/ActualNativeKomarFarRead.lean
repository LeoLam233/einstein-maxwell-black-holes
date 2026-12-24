import integration_tod3.RestActualNativeKomarFromOriginalProduct
import integration_tod3.RestActualNormalizedKomarOneAmbient
import integration_tod3.RestActualSameKomarConstantRestScale

/-! The exact boundary receipt at one actual harmonic far point.
The natural native section form reads the actual four-dimensional
two-form in the prescribed time slice; the inherited orientation
is unchanged by positive time normalization. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000

theorem rest_mass_actual_spatial_pull_is_time_slice_spatial_block
    (f : SpaceTimeModel→SpaceTimeModel) (B : Cov2) (τ : ℝ) (y : SpaceModel)
    (hf : DifferentiableAt ℝ f (restTimeWrittenSlice τ y)) (i j : Ix3) :
    restMassActualSpatialPullTwo (f ∘ restTimeWrittenSlice τ) B y i j=
      actualCoordinatePull f B (restTimeWrittenSlice τ y) i.succ j.succ := by
  have D := hf.hasFDerivAt.comp y (rest_time_written_slice_hasFDerivAt τ y)
  rw [rest_mass_actual_spatial_pull_two_reads_true_jacobian _ _ _ D.differentiableAt,
    actual_coordinatePull_chartB f B _ hf,D.fderiv]
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply,rest_spatial_to_true_axes]

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem rest_mass_actual_native_far_section_reads_chosen_orientation
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (ι : SpaceModel→M) (p : M) (x : SpaceModel)
    (ιC : ContMDiffAt NativeSpaceModel STModel ∞ ι x)
    (inside : ι x∈H.outside) (pS : ι x∈(extChartAt STModel p).source)
    (f : SpaceTimeModel→SpaceTimeModel) (τ c : ℝ) (c0 : 0<c)
    (hF : DifferentiableAt ℝ f (restTimeWrittenSlice τ x))
    (slice : ((extChartAt STModel p) ∘ ι)=ᶠ[𝓝 x](f ∘ restTimeWrittenSlice τ))
    (time : fderiv ℝ f (restTimeWrittenSlice τ x) (eAxis 0)=
      c • writtenGenerator H.flow p (f (restTimeWrittenSlice τ x)))
    (σ : ℝ) (σu : σ=1 ∨ σ= -1)
    (ori : 0<o.sign p (f (restTimeWrittenSlice τ x))*σ*(actualChartJacobian f (restTimeWrittenSlice τ x)).det) :
    restMassActualNativeSectionPointSign H o ι x=σ := by
  let e := extChartAt STModel p
  let z := restTimeWrittenSlice τ x
  let w := e (ι x)
  let J := actualChartJacobian f z
  let E := restMassActualNativeSectionAmbientFrame H ι p x
  let D : Matrix Ix4 Ix4 ℝ := Matrix.diagonal (Fin.cons c (fun _ : Ix3=>(1:ℝ)))
  let εold := o.sign p w
  have read : w=f z := slice.eq_of_nhds
  have hSd : fderiv ℝ (e ∘ ι) x=(fderiv ℝ f z).comp restSpatialToSpaceTime :=
    ((hF.hasFDerivAt.comp x (rest_time_written_slice_hasFDerivAt τ x)).congr_of_eventuallyEq slice).fderiv
  have JED : J=E*D := by
    ext i j
    change actualChartJacobian f z i j=(E*D) i j
    rw [actual_axis_jacobian f z hF]
    change (fderiv ℝ f z (eAxis j)) i=(E*D) i j
    rw [show D=Matrix.diagonal (Fin.cons c (fun _ : Ix3=>(1:ℝ))) from rfl,Matrix.mul_diagonal]
    refine Fin.cases ?_ (fun j=>?_) j
    · change fderiv ℝ f z (eAxis 0) i=writtenGenerator H.flow p w i*c
      rw [time,read]
      change c * writtenGenerator H.flow p (f z) i=writtenGenerator H.flow p (f z) i*c
      exact mul_comm _ _
    · change fderiv ℝ f z (eAxis j.succ) i=fderiv ℝ (e ∘ ι) x (endUnitAxis j) i*1
      rw [hSd,ContinuousLinearMap.comp_apply,rest_spatial_to_true_axes,mul_one]
  have detD : D.det=c := by
    unfold D
    rw [Matrix.det_diagonal,Fin.prod_univ_succ]
    simp
  have detE : J.det=E.det*c := by rw [JED,Matrix.det_mul,detD]
  have A : εold=1 ∨ εold= -1 := o.sign_unit p w (e.map_source pS)
    (by change e.symm (e (ι x))∈H.outside; rw [e.left_inv pS]; exact inside)
  have B : 0<εold*σ*J.det := by
    change 0<o.sign p w*σ*(actualChartJacobian f z).det
    rw [read]
    exact ori
  have J₀ : J.det≠0 := by intro eq; rw [eq,mul_zero] at B; exact lt_irrefl _ B
  have s : εold*restMassActualDetOrientation J.det=σ := by
    unfold restMassActualDetOrientation
    rw [←mul_div_assoc,rest_mass_actual_orientation_cocycle_mul_abs A σu B,
      mul_div_cancel_right₀ _ (abs_ne_zero.mpr J₀)]
  have c1 : restMassActualDetOrientation c=1 := by
    unfold restMassActualDetOrientation
    rw [abs_of_pos c0,div_self c0.ne']
  rw [detE,rest_mass_actual_det_orientation_product,c1,mul_one] at s
  exact ((rest_mass_actual_native_section_induced_sign_independent H o ι x (ι x) p ιC inside
    (mem_extChartAt_source _) pS).trans s)

#print axioms rest_mass_actual_spatial_pull_is_time_slice_spatial_block
#print axioms rest_mass_actual_native_far_section_reads_chosen_orientation
end
end EMClassification.Tod3.RestHarmonic
