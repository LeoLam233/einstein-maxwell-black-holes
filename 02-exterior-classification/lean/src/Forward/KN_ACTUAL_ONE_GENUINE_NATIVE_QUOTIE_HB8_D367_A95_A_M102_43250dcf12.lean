import TOD2_FORWARD_KN_ACTUAL_THE_PREFERRED_TRUE_SPATIAL_NORMAL_CHART_OWNS_ONE_OPEN_GERM_OF_ORIENTATION_PRESERVING_JACOBIANS_AND_ITS_REAL_INVERSE_DIFFERENTIAL_AT_EVERY_NEARBY_ORIGINAL_QUOTIENT_POINT_M100
import TOD2_FORWARD_KN_ACTUAL_THE_NONLINEAR_REPARAMETERIZED_HORIZONTAL_FRAME_READS_THE_ACTUAL_GRAM_STATIONARY_SHIFT_AND_DUALIZED_VERTICAL_CURVATURE_W_HFD16995E16_M100
namespace EMClassification.Tod3.Recovery
open Filter Set Tod4 PairedGeometry SpinClifford SpatialChartCovariance Matrix
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
local notation "E" => SpaceTimeModel

theorem kn_actual_an_original_moving_stationary_horizontal_room_produces_its_same_positive_normal_spatial_chart_and_one_true_spacetime_germ_with_all_reparametrized_horizontal_Gram_shift_vertical_curvature_and_projection_rows
    (π:E→L[ℝ]SpaceModel) (A:Cov2) (e:Ix3→E→E) (T:E) (h:SpatialCov2) (Q:SpaceModel→SpinRealMatrix) (X:SpaceModel→V3) (x:E)
    (sy:∀ᶠ y in 𝓝 (π x),(h y).transpose=h y)
    (po:∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h (π x)) v)
    (dh:∀a b,DifferentiableAt ℝ (fun y=>h y a b) (π x))
    (old:∀ᶠ z in 𝓝 x,(∀i,DifferentiableAt ℝ (e i) z) ∧ (∀i,π (e i z)=endUnitAxis i) ∧
      (∀i j,chartB A z (e i z) (e j z)=h (π z) i j) ∧
      (∀i,chartB A z T (e i z)=(h (π z) *ᵥ X (π z)) i) ∧
      (∀i j,chartTrueFieldBracket (e i) (e j) z=Q (π z) i j • T) ∧ (Q (π z)).transpose= -Q (π z)):
    ∃(f g:SpaceModel→SpaceModel),ContDiff ℝ ∞ f ∧ f 0=π x ∧ g (π x)=0 ∧
      actualSpatialJacobian f 0=actualSpinFrame (h (π x)) ∧
      actualCoordinatePull f h 0=1 ∧ (∀d a b,normCutSpatialPartial (fun y=>actualCoordinatePull f h y a b) 0 d=0) ∧
      let σ:=g∘π
      let J:=actualSpatialJacobian f
      let C:=fun a i:Ix3=>fun z:E=>J (σ z) a i
      let W:=knActualHorizontalBasisChange e C
      let k:=actualCoordinatePull f h
      let X':=fun y=> (J y)⁻¹ *ᵥ X (f y)
      let c':=fun y=>horizontalCurvatureDensityRead (actualHorizontalChartDensity k y) ((J y).transpose*Q (f y)*J y)
      ∀ᶠ z in 𝓝 x,DifferentiableAt ℝ σ z ∧ (∀a i,DifferentiableAt ℝ (C a i) z) ∧
        (∀i,fderiv ℝ σ z (W i z)=endUnitAxis i) ∧
        (∀i j,chartB A z (W i z) (W j z)=k (σ z) i j) ∧
        (∀i,chartB A z T (W i z)=(k (σ z) *ᵥ X' (σ z)) i) ∧
        ∀i j,chartTrueFieldBracket (W i) (W j) z=
          (actualHorizontalChartDensity k (σ z) • horizontalCurvatureMatrix (c' (σ z))) i j • T:=by
  obtain ⟨f,g,fs,f0,gx,j0,normal,first,JJ,wind⟩:=
    kn_actual_the_canonical_normal_chart_of_the_very_same_original_positive_spatial_metric_has_a_single_positive_orientation_window_with_its_true_two_sided_inverse_and_its_spatial_differential_at_every_neighboring_original_point h (π x) sy po dh
  obtain ⟨hg,cpos⟩:=actual_spin_coframe_gram_positive (h (π x)) (fun i j=>congrFun (congrFun sy.self_of_nhds j) i) po
  have hp:0<(h (π x)).det:=by rw [←hg,det_mul,det_transpose];exact mul_pos cpos cpos
  have hc:ContinuousAt h (π x):=continuousAt_pi.mpr (fun a=>continuousAt_pi.mpr (fun b=>(dh a b).continuousAt))
  have cd:Continuous (fun m:SpinRealMatrix=>m.det):=(@continuous_id SpinRealMatrix _).matrix_det
  have dc:ContinuousAt (fun y=>(h y).det) (π x):=cd.continuousAt.comp hc
  have det:∀ᶠ z in 𝓝 x,0<(h (π z)).det:=π.continuous.continuousAt.eventually (dc (Ioi_mem_nhds hp))
  refine ⟨f,g,fs,f0,gx,j0,normal,first,?_⟩
  intro σ J C W k X' c'
  filter_upwards [old,π.continuous.continuousAt.eventually wind,det] with z rz iz hd
  obtain ⟨de,axis,met,shift,br,anti⟩:=rz
  obtain ⟨fg,rev,dg,jp⟩:=iz
  let y:=σ z
  have fy:f y=π z:=fg
  obtain ⟨ds,dc,dx,curl⟩:=
    kn_actual_the_quadratic_original_spatial_normal_chart_has_an_honest_moving_horizontal_reparametrization_with_unit_projected_axes_and_exact_transformed_vertical_bracket_from_symmetry_of_its_true_hessian π f g e z T (Q (π z)) de axis br fg rev dg (fs.contDiffAt.of_le (by simp))
  have read:k y=(J y).transpose*h (π z)*J y:=by
    change (actualChartJacobian f y).transpose*h (f y)*actualChartJacobian f y=_
    rw [←JJ y,fy]
  have pos:0<((J y).transpose*h (π z)*J y).det:=by
    rw [det_mul,det_mul,det_transpose];exact mul_pos (mul_pos jp hd) jp
  obtain ⟨gm,xm,cm⟩:=
    kn_actual_the_same_spatial_jacobian_in_the_true_moving_horizontal_normal_chart_pulls_the_actual_Gram_and_shift_and_reads_the_vertical_bracket_as_its_own_densitized_curvature A e C z T (h (π z)) (Q (π z)) (X (π z)) met shift (isUnit_iff_ne_zero.mpr jp.ne') pos anti
  refine ⟨ds,dc,dx,?_,?_,?_⟩
  · intro i j;rw [show k (σ z)=(J y).transpose*h (π z)*J y from read];exact gm i j
  · intro i;change chartB A z T (W i z)=(k y *ᵥ ((J y)⁻¹ *ᵥ X (f y))) i;rw [fy,read];exact xm i
  · intro i j
    have curve:actualHorizontalChartDensity k y • horizontalCurvatureMatrix (c' y)=(J y).transpose*Q (π z)*J y:=by
      change Real.sqrt (k y).det • horizontalCurvatureMatrix (horizontalCurvatureDensityRead (Real.sqrt (k y).det) ((J y).transpose*Q (f y)*J y))=_
      rw [fy,read];exact cm
    rw [curve]
    exact curl i j

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_an_original_moving_stationary_horizontal_room_produces_its_same_positive_normal_spatial_chart_and_one_true_spacetime_germ_with_all_reparametrized_horizontal_Gram_shift_vertical_curvature_and_projection_rows
