import TOD2_FORWARD_KN_ACTUAL_PULLING_THE_NATIVE_RAISED_TWO_FORM_ON_THE_TRUE_SHIFT_THROUGH_ONE_ACTUAL_SPATIAL_RECHART_PRESERVES_ITS_FULL_INTRINSIC_DI_HFAD1792035_M105
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_METRIC_SHIFT_AND_DENSITIZED_CURVATURE_OF_A_POSITIVE_SPATIAL_NORMAL_ROOM_REMAIN_SMOOTH_POSITIVE_NATIVE_QUOTIENT_DATA_IN_THE_SAME_FORWARD_RECHART_M103
import TOD2_FORWARD_KN_ACTUAL_THE_GLOBAL_RAISED_PHYSICAL_VECTOR_FROM_THE_ORIGINAL_CURVATURE_TWO_FORM_AND_STATIONARY_SHIFT_HAS_IN_EVERY_NORMAL_CHART_T_H2318E41E63_M99
namespace EMClassification.Tod3.Recovery
open SpatialChartCovariance ChartCovariance
open Set Filter Matrix Tod4 RestHarmonic SpinClifford PairedGeometry SwitchedFlux
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
theorem kn_actual_the_two_intrinsic_Gauss_quantities_on_the_true_unrecharted_physical_horizontal_section_are_exactly_the_true_Ricci_scalar_and_the_raised_twist_shift_divergence_obtained_in_its_own_spatial_normal_chart
    (Ω V:Set SpaceModel) (oo:IsOpen Ω) (vo:IsOpen V)
    (h:SpatialCov2) (Q:SpaceModel→SpinRealMatrix) (X:SpaceModel→V3) (f:SpaceModel→SpaceModel)
    (fs:ContDiff ℝ ∞ f) (mv:MapsTo f V Ω) (jpos:∀z∈V,0<(actualSpatialJacobian f z).det)
    (hs:∀i j,ContDiffOn ℝ ∞ (fun z=>h z i j) Ω)
    (qs:∀i j,ContDiffOn ℝ ∞ (fun z=>Q z i j) Ω)
    (xs:∀i,ContDiffOn ℝ ∞ (fun z=>X z i) Ω)
    (sy:∀z∈Ω,(h z).transpose=h z) (sk:∀z∈Ω,(Q z).transpose= -Q z)
    (sp:∀z∈Ω,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h z) v) (x:SpaceModel) (hx:x∈V):
    let J:=actualSpatialJacobian f
    let k:=actualCoordinatePull f h
    let X':=fun z=> (J z)⁻¹ *ᵥ X (f z)
    let c':=fun z=>horizontalCurvatureDensityRead (actualHorizontalChartDensity k z) ((J z).transpose*Q (f z)*J z)
    let Z:=fun z=>(h z)⁻¹ *ᵥ (Q z *ᵥ X z)
    k x=1 → (∀d i j,normCutSpatialPartial (fun z=>k z i j) x d=0) →
      actualHorizontalIntrinsicScalar k x=actualNativeFullScalarCurvature h (f x) ∧
      actualHorizontalIntrinsicDivergence k (fun z=>cross3 (X' z) (c' z)) x=actualHorizontalIntrinsicDivergence h Z (f x):=by
  intro J k X' c' Z one flat
  have Hmat(y:SpaceModel):J y=actualChartJacobian f y:=by
    ext a i
    exact (actual_spatial_transfer_axis (fderiv ℝ f y) a i).trans (actual_axis_jacobian f y (fs.differentiable (by simp) y) a i).symm
  have Kmat(y:SpaceModel):k y=(J y).transpose*h (f y)*J y:=by
    change (actualChartJacobian f y).transpose*h (f y)*actualChartJacobian f y=_
    rw [←Hmat]
  have metric:k=actualNativeSpatialMetricPull h f:=funext Kmat
  have oj(y:SpaceModel)(hy:y∈V):IsUnit (actualChartJacobian f y).det:=by rw [←Hmat];exact (jpos y hy).ne'.isUnit
  have ssy(y:SpaceModel)(hy:y∈Ω)(i j:Ix3):h y i j=h y j i:=congrFun (congrFun (sy y hy) j) i
  have oldPos(y:SpaceModel)(hy:y∈Ω):0<(h y).det:=by
    obtain ⟨hg,cp⟩:=actual_spin_coframe_gram_positive (h y) (ssy y hy) (sp y hy)
    rw [←hg,Matrix.det_mul,Matrix.det_transpose];exact mul_pos cp cp
  obtain ⟨ks,xr,cr,data⟩:=kn_actual_the_real_normal_spatial_metric_shift_and_curvature_fields_have_all_true_first_jets_and_positivity_throughout_the_original_positive_coordinate_window_without_any_new_coefficient_assumptions f fs V h X Q jpos
    (fun y hy a b=>(hs a b).contDiffAt (oo.mem_nhds (mv hy))) (fun y hy i=>(xs i).contDiffAt (oo.mem_nhds (mv hy)))
    (fun y hy a b=>(qs a b).contDiffAt (oo.mem_nhds (mv hy))) (fun y hy=>sy _ (mv hy)) (fun y hy=>sp _ (mv hy))
  let Vc:=knActualRaisedCurvatureCrossShift k X' c'
  let Z':=actualNativeSpatialVectorPull f Z
  have vEq(y:SpaceModel)(hy:y∈V):Vc y=Z' y:=by
    let R:SpinRealMatrix:=(J y).transpose*Q (f y)*J y
    have skew:R.transpose= -R:=by simp [R,Matrix.transpose_mul,sk _ (mv hy),Matrix.mul_assoc]
    have rho:actualHorizontalChartDensity k y≠0:=(Real.sqrt_pos.mpr (data y hy).2.1).ne'
    have re:=horizontalCurvature_density_read_inverse (actualHorizontalChartDensity k y) rho R (fun i j=>congrFun (congrFun skew j) i)
    change (k y)⁻¹ *ᵥ ((actualHorizontalChartDensity k y • horizontalCurvatureMatrix (horizontalCurvatureDensityRead (actualHorizontalChartDensity k y) R)) *ᵥ ((J y)⁻¹ *ᵥ X (f y)))=_
    rw [re,Kmat]
    exact kn_actual_the_new_raised_physical_two_form_applied_to_the_normalized_shift_is_precisely_the_contravariant_pull_of_the_original_raised_vector (h (f y)) (Q (f y)) (J y) (X (f y)) (oldPos _ (mv hy)).ne'.isUnit (jpos y hy).ne'.isUnit
  have hOld(i:Ix3):ContDiffOn ℝ ∞ (fun z=>Z z i) Ω:=by
    change ContDiffOn ℝ ∞ (fun z=>∑j:Ix3,((h z)⁻¹) i j*(∑a:Ix3,Q z j a*X z a)) Ω
    exact ContDiffOn.sum (fun j _=>(actual_native_spin_inverse_h_smooth Ω h hs ssy sp i j).mul (ContDiffOn.sum (fun a _=>(qs j a).mul (xs a))))
  have js(a i:Ix3):ContDiffOn ℝ ∞ (fun y=>J y a i) V:=by
    let L: (SpaceModel→L[ℝ]SpaceModel)→L[ℝ]ℝ:=(PiLp.proj 2 (fun _:Ix3=>ℝ) a).comp (ContinuousLinearMap.apply ℝ SpaceModel (endUnitAxis i))
    have val:(fun y=>J y a i)=(fun y=>L (fderiv ℝ f y)):=funext (fun y=>actual_spatial_transfer_axis _ a i)
    rw [val]
    intro y _
    exact (L.contDiff.contDiffAt.comp y (fs.contDiffAt.fderiv_right (m:=∞) (by simp))).contDiffWithinAt
  have newZ(i:Ix3):ContDiffOn ℝ ∞ (fun z=>Z' z i) V:=by
    change ContDiffOn ℝ ∞ (fun z=>∑j:Ix3,((J z)⁻¹) i j*Z (f z) j) V
    exact ContDiffOn.sum (fun j _=>(actualMatrix_inverse_coefficient_contDiffOn V J js (fun v hv=>(jpos v hv).ne') i j).mul ((hOld j).comp fs.contDiffOn mv))
  have Ev:Vc=ᶠ[𝓝 x]Z':=by filter_upwards [vo.mem_nhds hx] with y hy;exact vEq y hy
  have equal:actualHorizontalIntrinsicDivergence k Vc x=actualHorizontalIntrinsicDivergence k Z' x:=by
    unfold actualHorizontalIntrinsicDivergence
    have fjet(i:Ix3):normCutSpatialPartial (fun y=>Vc y i) x i=normCutSpatialPartial (fun y=>Z' y i) x i:=by
      have e:(fun y=>Vc y i)=ᶠ[𝓝 x](fun y=>Z' y i):=Ev.mono (fun y h=>congrFun h i)
      unfold normCutSpatialPartial
      rw [e.fderiv_eq]
    simp only [fjet,Ev.self_of_nhds]
  have kp(y:SpaceModel)(hy:y∈V)(i j:Ix3):k y i j=k y j i:=congrFun (congrFun (data y hy).1 j) i
  have hj(i j:Ix3):DifferentiableAt ℝ (fun z=>k z i j) x:=((ks i j).contDiffAt (vo.mem_nhds hx)).differentiableAt (by simp)
  have near:∀ᶠ y in 𝓝 x,(k y).transpose=k y:=by filter_upwards [vo.mem_nhds hx] with y hy;exact (data y hy).1
  have nearOld:∀ᶠ y in 𝓝 (f x),(h y).transpose=h y:=by filter_upwards [oo.mem_nhds (mv hx)] with y hy;exact sy y hy
  have div:=kn_actual_intrinsic_physical_vector_divergence_is_unchanged_under_the_true_spatial_rechart_without_an_orientation_or_normal_coordinate_sign h f Z x (fs.contDiffAt.of_le (by simp)) (jpos x hx).ne'.isUnit (oldPos _ (mv hx))
    (fun i j=>((hs i j).contDiffAt (oo.mem_nhds (mv hx))).differentiableAt (by simp)) nearOld
    (fun i=>((hOld i).contDiffAt (oo.mem_nhds (mv hx))).differentiableAt (by simp))
    (metric ▸ (data x hx).2.1) (metric ▸ hj) (metric ▸ near)
    (fun i=>((newZ i).contDiffAt (vo.mem_nhds hx)).differentiableAt (by simp))
  have paid:= (kn_actual_the_divergence_of_the_original_physically_raised_curvature_times_shift_is_the_true_divergence_in_the_Gauss_book_because_their_complete_first_jets_agree_at_the_one_normal_point V vo k ks kp (fun y hy=>(data y hy).2.2) x hx one flat X' c'
    (fun i=>((xr i).contDiffAt (vo.mem_nhds hx)).differentiableAt (by simp)) (fun i=>((cr i).contDiffAt (vo.mem_nhds hx)).differentiableAt (by simp))).2
  refine ⟨(kn_actual_the_full_native_curvature_scalar_of_the_original_horizontal_spatial_metric_is_the_coordinate_horizontal_Gauss_scalar_in_one_of_its_true_normal_rooms h f V Ω vo oo fs.contDiffOn mv oj hs sy sp x hx one).symm,?_⟩
  rw [←paid];exact equal.trans (by simpa only [metric] using div)
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_two_intrinsic_Gauss_quantities_on_the_true_unrecharted_physical_horizontal_section_are_exactly_the_true_Ricci_scalar_and_the_raised_twist_shift_divergence_obtained_in_its_own_spatial_normal_chart
