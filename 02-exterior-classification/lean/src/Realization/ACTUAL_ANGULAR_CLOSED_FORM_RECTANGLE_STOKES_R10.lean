import TOD2_REALIZATION_ACTUAL_ANGULAR_HOMOTOPY_TRUE_WRITTEN_MAP_R8
import integration_tod3.SpinActualNativeCollarFTC

/-! Stokes directly for the nested theta-phi integral in C30R.
The two polar cap side terms are pointwise zero and the azimuth
side terms cancel by the actual periodic identification. -/
namespace EMClassification.ConverseGlue
open Set Function Filter MeasureTheory Tod3.ChartCovariance Tod3.StationaryRicci
open Tod3.SpinCompactness Tod3.SpinClifford Tod3.SpinWeak
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2050000
local notation "E" => SpaceTimeModel

def actualSphereAngularParameterCL : CubePoint →L[ℝ] E :=
  actualSphereHomotopySpatialInclusion.comp actualSpaceCubeCL.symm.toContinuousLinearMap

theorem original_actual_angular_parameter_CL_reads
    (θ φ s:ℝ) :
    actualSphereAngularParameterCL ((θ,φ),s)=actualAngularParameters θ φ s := by
  have H:=actual_spaceCube_linear_axes (actualSpaceCubeCL.symm ((θ,φ),s))
  rw [actualSpaceCubeCL.apply_symm_apply] at H
  ext i
  fin_cases i
  · rfl
  · exact H.1.symm
  · exact H.2.1.symm
  · exact H.2.2.symm

theorem original_actual_angular_parameter_Cube_axes (i:Ix3) :
    actualSphereAngularParameterCL (cubeCoordinate i)=eAxis i.succ := by
  fin_cases i <;> ext j <;> fin_cases j <;> rfl

theorem original_actual_measured_angular_rectangle_is_nested_integral
    (v:ℝ×ℝ→ℝ) (V:Continuous v) :
    let μ:=(actualSpinRectMeasure 0 Real.pi).prod (actualSpinRectMeasure 0 (2*Real.pi))
    (∫ z,v z ∂μ)=(∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,v (θ,φ)) := by
  intro μ
  have I : Integrable v μ:=actual_cube_face_integrable_continuous v V _ _ _ _
  rw [integral_prod _ I,intervalIntegral.integral_of_le Real.pi_pos.le]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun θ=>by
    change (∫ y:ℝ,v (θ,y) ∂actualSpinRectMeasure 0 (2*Real.pi))=
      ∫ φ in (0:ℝ)..2*Real.pi,v (θ,φ)
    exact (intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*Real.pi)).symm)

theorem original_actual_coordinate_pull_smooth_rows
    (B:Cov2) (f:E→E) (F:ContDiff ℝ ∞ f) (S:∀ i j,ContDiff ℝ ∞ (fun z=>B z i j))
    (i j:Ix4) : ContDiff ℝ ∞ (fun z=>actualCoordinatePull f B z i j) := by
  have T (a d:Ix4):ContDiff ℝ ∞ (fun z=>actualChartJacobian f z a d):=by
    have U : (fun z=>actualChartJacobian f z a d)=
        (fun z=>axisRead a (fderiv ℝ f z (eAxis d))) := by
      funext z
      exact actual_axis_jacobian f z (F.differentiable (by simp) z) a d
    rw [U]
    exact (axisRead a).contDiff.comp ((F.fderiv_right (by simp)).clm_apply contDiff_const)
  unfold actualCoordinatePull
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  apply ContDiff.sum
  intro k _
  refine (ContDiff.sum (fun l _=>(T l i).mul ((S l k).comp F))).mul (T k j)

theorem original_actual_closed_two_form_flux_same_at_homotopy_ends
    (B:Cov2) (f:E→E) (F:ContDiff ℝ ∞ f)
    (S:∀i j,ContDiff ℝ ∞ (fun z=>B z i j))
    (alt:∀z,(B z).transpose= -B z) (a b:ℝ) (A:a≤b)
    (closed:∀θ∈Icc (0:ℝ) Real.pi,∀φ∈Icc (0:ℝ) (2*Real.pi),∀s∈Icc a b,
      ∀i j k,exteriorDerivative B (f (actualAngularParameters θ φ s)) i j k=0)
    (pole:∀φ s,actualCoordinatePull f B (actualAngularParameters Real.pi φ s) 2 3=
      actualCoordinatePull f B (actualAngularParameters 0 φ s) 2 3)
    (az:∀θ s,actualCoordinatePull f B (actualAngularParameters θ (2*Real.pi) s) 3 1=
      actualCoordinatePull f B (actualAngularParameters θ 0 s) 3 1) :
    (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,
      actualCoordinatePull f B (actualAngularParameters θ φ b) 1 2)=
    (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,
      actualCoordinatePull f B (actualAngularParameters θ φ a) 1 2) := by
  let Q:=actualCoordinatePull f B
  let L:=actualSphereAngularParameterCL
  let P : Fin 3→E→ℝ := fun i=>![fun z=>Q z 2 3,fun z=>Q z 3 1,fun z=>Q z 1 2] i
  let W : Fin 3→CubePoint→ℝ := fun i z=>P i (L z)
  have C (i:Ix3):ContDiff ℝ ∞ (P i):=by
    fin_cases i
    · exact original_actual_coordinate_pull_smooth_rows B f F S 2 3
    · exact original_actual_coordinate_pull_smooth_rows B f F S 3 1
    · exact original_actual_coordinate_pull_smooth_rows B f F S 1 2
  have D (i:Ix3):ContDiff ℝ ∞ (W i):=(C i).comp L.contDiff
  have T (p:CubePoint) (i:Ix3) : chartDirectional (cubeCoordinate i) (W i) p=
      chartPartial (P i) (L p) i.succ := by
    unfold chartDirectional chartPartial
    change fderiv ℝ (P i ∘ (L:CubePoint→E)) p (cubeCoordinate i)=_
    rw [fderiv_comp p ((C i).differentiable (by simp) _ ) L.differentiableAt,L.fderiv]
    change (fderiv ℝ (P i) (L p)) (L (cubeCoordinate i))=_
    rw [original_actual_angular_parameter_Cube_axes]
  have density (p:CubePoint) : (∑i,chartDirectional (cubeCoordinate i) (W i) p)=
      exteriorDerivative Q (L p) 1 2 3 := by
    rw [Fin.sum_univ_three]
    simp only [T]
    rfl
  let μ:=(actualSpinRectMeasure 0 Real.pi).prod (actualSpinRectMeasure 0 (2*Real.pi))
  let ν:=actualSpinRectMeasure a b
  have Z : (fun p=>∑i,chartDirectional (cubeCoordinate i) (W i) p)=ᵐ[μ.prod ν] (fun _=>0) := by
    let box: Set CubePoint:=(Ioc 0 Real.pi ×ˢ Ioc 0 (2*Real.pi)) ×ˢ Ioc a b
    have MM : μ.prod ν=cubeLebesgue.restrict box:=by
      unfold μ ν actualSpinRectMeasure box cubeLebesgue
      rw [Measure.prod_restrict,Measure.prod_restrict]
    rw [MM]
    filter_upwards [ae_restrict_mem ((measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc :
      MeasurableSet box)] with p X
    rcases p with ⟨⟨θ,φ⟩,s⟩
    rw [density,show L ((θ,φ),s)=actualAngularParameters θ φ s from original_actual_angular_parameter_CL_reads ..]
    rw [actual_coordinate_exteriorDerivative_pull B f _
      ((F.contDiffAt).of_le (by simp)) (fun i j=>(S i j).differentiable (by simp) _) (alt _) 1 2 3]
    unfold coordinatePullThree
    simp [closed θ (Ioc_subset_Icc_self X.1.1) φ (Ioc_subset_Icc_self X.1.2) s
      (Ioc_subset_Icc_self X.2)]
  have ZERO : (∫ p,∑i,chartDirectional (cubeCoordinate i) (W i) p ∂μ.prod ν)=0:=
    (integral_congr_ae Z).trans (integral_zero ..)
  have int := actual_spin_collar_box_FTC W D 0 Real.pi 0 (2*Real.pi) a b Real.pi_pos.le
    (by positivity) A
    (fun φ s=>by
      change Q (L ((Real.pi,φ),s)) 2 3=Q (L ((0,φ),s)) 2 3
      simpa only [L,original_actual_angular_parameter_CL_reads] using pole φ s)
    (fun θ s=>by
      change Q (L ((θ,2*Real.pi),s)) 3 1=Q (L ((θ,0),s)) 3 1
      simpa only [L,original_actual_angular_parameter_CL_reads] using az θ s)
  change (∫ p,∑i,chartDirectional (cubeCoordinate i) (W i) p ∂μ.prod ν)=_ at int
  rw [ZERO] at int
  have U (s:ℝ) : (∫ q:ℝ×ℝ,W 2 (q,s) ∂μ)=
      ∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,Q (actualAngularParameters θ φ s) 1 2 := by
    rw [original_actual_measured_angular_rectangle_is_nested_integral
      (fun q:ℝ×ℝ=>W 2 (q,s)) ((D 2).continuous.comp (continuous_id.prodMk continuous_const))]
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro φ _
    change Q (L ((θ,φ),s)) 1 2=_
    rw [show L ((θ,φ),s)=actualAngularParameters θ φ s from original_actual_angular_parameter_CL_reads ..]
  rw [U a,U b] at int
  exact sub_eq_zero.mp int.symm

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_angular_parameter_CL_reads
#print axioms EMClassification.ConverseGlue.original_actual_angular_parameter_Cube_axes
#print axioms EMClassification.ConverseGlue.original_actual_measured_angular_rectangle_is_nested_integral
#print axioms EMClassification.ConverseGlue.original_actual_coordinate_pull_smooth_rows
#print axioms EMClassification.ConverseGlue.original_actual_closed_two_form_flux_same_at_homotopy_ends
