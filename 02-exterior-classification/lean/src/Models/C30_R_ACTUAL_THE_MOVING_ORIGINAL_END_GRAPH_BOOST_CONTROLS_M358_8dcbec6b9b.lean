import TOD2_C30R_ACTUAL_IN_THE_GENUINE_ORIGINAL_HARMONIC_ORBIT_CHART_THE_STATIONARY_QUOTIENT_OF_ANY_SMOOTH_PHYSICAL_CUT_AND_ITS_OWN_ACTUAL_TANGENTS_EQUALS_THE_MARKED_ADM_METRIC_WITHOUT_A_SLOPE_INPUT_M316
import TOD2_C30R_ACTUAL_THE_ONE_TRUE_SECTION_IN_ITS_GENUINE_ADM_CHART_HAS_THE_ACTUAL_RECHARTED_METRIC_MIXED_FORM_AND_ALL_THREE_FAR_SHIFT_BOUNDS_FROM_THE_ONE_ORIGINAL_DIRAC_BUDGET_M298
import TOD2_C30R_ACTUAL_ANY_TRUE_PHYSICAL_SECTION_OF_THE_REGISTERED_OLD_HARMONIC_ADM_END_HAS_THE_ORIGINAL_ERNST_MASS_MONOPOLE_AND_ALL_UNSCALED_OLD_QUOTIENT_LIMITS_ALONG_EVERY_MOVING_SPHERICAL_RAY_M328
import TOD2_FORWARD_KN_ACTUAL_THE_RAW_ADM_ERNST_AND_THE_ORIGINAL_KILLING_SECTION_DEFINE_ONE_GLOBAL_TRANSFORMED_METRIC_WHOSE_NATIVE_TENSOR_PULL_IS_THE_CERTIFIED_FORWARD_TRANSFORM_M83
import TOD2_REALIZATION_KN_OFFSHELL_S0_TRANSFORMED_COMPLEX_COEFFICIENT_R4

/-! The full unscaled horizontal Gram at original ADM infinity, in the imposed
physical section rather than an auxiliary guess for its tilt. The positive
old ADM mass itself keeps the original rank denominator nonzero far out.
One pointwise physical norm budget on the genuine fixed atlas controls every
moving native frame; even the choice of angular path on the sphere is free. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry KNConverse ChartCovariance SpatialChartCovariance
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13500000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_every_sheet_of_moving_original_ADM_sphere_rays_reads_the_true_horizontal_section_Gram_at_its_measured_mass_scale_and_a_vanishing_genuine_shift_without_any_independent_height_or_boost_assumption
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ) (mass:0<D.sameADMMass)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (R:ℝ) (RP:D.productRadius≤R) (tgt:e.target={y|R<‖y‖})
    (cut:∀y∈e.target,(D.product (0,e.symm y)).val=restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (x:ℝ→SpaceModel) (rr:∀ᶠr:ℝ in atTop,‖x r‖=r):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let T: (w:M)→TVec w:=fun w=>D.a⁻¹ • H.T w
    let ξ:=fun b=>knActualNativeMapOneform (κ∘(A.chart b).symm) (fun w=>met w (T w))
    let q:=fun y:SpaceModel=>e.symm y
    let J:=fun y=>actualChartJacobian ((A.chart (q y))∘e.symm) y
    let h:=fun y=>(J y).transpose*A.metric (q y) (A.chart (q y) (q y))*J y
    ContMDiff CutModel STModel ∞ σ →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (∀b,ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart b) (A.chart b).source) →
    (∀b,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart b).symm (A.chart b).target) →
    (∀b z,A.metric b z=restMassActualNativeSpatialSectionPull (κ∘(A.chart b).symm) met z) →
    (∀b,let z:=A.chart b b; (∀i j,A.metric b z i j=A.metric b z j i) ∧
      (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric b z) v) ∧
      sq3 ((actualSpinFrame (A.metric b z)).transpose *ᵥ ξ b z)≤1) →
    Tendsto (fun r:ℝ=>r^2 • h (x r)) atTop (𝓝 (D.sameADMMass^2 • (1:SpinRealMatrix))) ∧
      ∀i:Ix3,Tendsto (fun r=>knActualNativeMapOneform (κ∘e.symm) (fun w=>met w (T w)) (x r) i) atTop (𝓝 0):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro κ met T ξ q J h ss ei ac ai cm book
  let s:=κ∘e.symm
  let w:=fun r:ℝ=>s (x r)
  let G:=fun r:ℝ=>H.g (w r)
  let tr:=fun r:ℝ=>T (w r)
  let cl:=actualRecoveryOriginalSectionClock H D σ
  let clock:ℝ→E→L[ℝ]ℝ:=fun r=>mfderiv STModel RModel cl (w r)
  let V:=fun (r:ℝ)(i:Ix3)=>mfderiv NativeSpaceModel STModel s (x r) (endUnitAxis i)
  let U:=fun r:ℝ=>(1-knActualRawPhysicalMarkedErnst H D (w r))/2
  let B:=fun r:ℝ=>knActualOriginalSectionTransformedMetricCLM (G r) (tr r) (clock r) (Complex.normSq (U r))
  let z:=fun r:ℝ=>restTimeWrittenSlice τ (x r)
  let C:=D.A.toPhysicalChart
  have mS(r:ℝ):met (w r)=B r:=by
    change knActualOriginalSectionTransformedMetricCLM _ _ _ (Complex.normSq (StationaryTransform.chiAngle (U r) (Real.pi/2)))=_
    rw [kn_sZero_actual_angle_uses_U]
  have far:∀ᶠr:ℝ in atTop,x r∈e.target ∧ max R D.cutRadius<‖x r‖:=by
    filter_upwards [rr,eventually_gt_atTop (max R D.cutRadius)] with r rad l
    have hh:max R D.cutRadius<‖x r‖:=by rwa [rad]
    exact ⟨tgt.symm ▸ (le_max_left _ _).trans_lt hh,hh⟩
  have native:=kn_actual_one_registered_harmonic_end_chart_of_the_original_ADM_product_reads_the_same_projective_mass_on_every_actual_section_and_the_measured_old_stationary_norm_and_all_nine_quotient_limits_for_any_angular_ray H τ D σ sec e R RP tgt cut x rr
  have old:∀ᶠr:ℝ in atTop, -(G r (tr r) (tr r))= -(C.metric (z r) 0 0) ∧ ∀i j:Ix3,
      (-(G r (tr r) (tr r)))*G r (V r i) (V r j)+G r (tr r) (V r i)*G r (tr r) (V r j)=restActualPhysicalOrbitMetric C.metric (z r) i j:=
    far.mono (fun r hr=>kn_actual_the_same_original_harmonic_orbit_chart_reads_the_old_quotient_of_every_true_smooth_section_on_its_actual_tangent_columns_with_arbitrary_section_clock_and_all_time_on_the_same_ADM_tube H τ D σ sec (max R D.cutRadius) (le_max_right ..) (RP.trans (le_max_left ..)) e cut (x r) hr.1 hr.2 ss ei)
  have fone:Tendsto (fun r:ℝ=> -(G r (tr r) (tr r))) atTop (𝓝 1):=native.2.1.congr' (old.mono fun _ o=>o.1.symm)
  have go:Tendsto (fun (r:ℝ) (i j:Ix3)=>(-(G r (tr r) (tr r)))*G r (V r i) (V r j)+G r (tr r) (V r i)*G r (tr r) (V r j)) atTop (𝓝 (1:SpinRealMatrix)):=
    native.2.2.congr' (old.mono fun _ o=>Matrix.ext fun i j=>(o.2 i j).symm)
  have Upos:∀ᶠr:ℝ in atTop,Complex.normSq (U r)≠0:=by
    have nu:(D.sameADMMass:ℂ)≠0:=Complex.ofReal_ne_zero.mpr mass.ne'
    exact (native.1.eventually_ne nu).mono (fun _ h=>ne_of_gt (Complex.normSq_pos.mpr (right_ne_zero_of_mul h)))
  have qp:∀ᶠr:ℝ in atTop,1+G r (tr r) (tr r)≠0:=by
    have leading:=(rest_actual_original_critical_read_on_any_moving_sphere D.critical (.inl (0,0)) x rr).1
    change Tendsto (fun r:ℝ=>r*(C.metric (z r) 0 0-originalRestFlatMetric 0 0)) atTop (𝓝 (D.critical.coefficient (.inl (0,0)))) at leading
    rw [(rest_actual_flat_time0_and_mixed 0).1] at leading
    have coef:D.critical.coefficient (.inl (0,0))=2*D.sameADMMass:=by unfold RestActualOriginalPhysicalEndReceipt.sameADMMass;ring
    have large:=leading.eventually_ne (coef.trans_ne (mul_ne_zero (by norm_num) mass.ne'))
    filter_upwards [old,large] with r ho hn
    rw [neg_inj.mp ho.1,add_comm]
    simpa only [sub_neg_eq_add] using (right_ne_zero_of_mul hn)
  have smooth:ContMDiff CutModel STModel ∞ κ:=contMDiff_subtype_val.comp ss
  have zero:cl∘s=fun _=>0:=by
    funext y
    let v:=σ (q y)
    have eq:cl v.val=D.a*((D.product.symm v).1-(D.product.symm (σ (H.actualOrbitProjection v))).1):=
      actual_recovery_extended_DOC_read_on_its_physical_source H _ _ v
    change cl v.val=0
    rw [eq,show H.actualOrbitProjection v=q y from sec _,sub_self,mul_zero]
  have clocks(r:ℝ)(hy:x r∈e.target):clock r (tr r)=1 ∧ ∀i:Ix3,clock r (V r i)=0:=by
    refine ⟨actual_recovery_original_normalized_section_clock_differential_is_one_before_ANY_model H D σ ss (σ (q (x r))),?_⟩
    have c:=kn_actual_the_original_clock_of_one_smooth_physical_section_is_smooth_on_the_whole_actual_DOC_before_choosing_an_orbit_chart H D σ ss (σ (q (x r)))
    have k:MDifferentiableAt NativeSpaceModel STModel s (x r):=
      ((smooth.contMDiffAt).comp (x r) (ei.contMDiffAt (e.open_target.mem_nhds hy))).mdifferentiableAt (by simp)
    have dd:=mfderiv_comp (I:=NativeSpaceModel) (I':=STModel) (I'':=RModel) (x r) (c.mdifferentiableAt (by simp)) k
    change mfderiv NativeSpaceModel RModel (cl∘s) (x r)=(clock r).comp (mfderiv NativeSpaceModel STModel s (x r)) at dd
    rw [zero,mfderiv_const] at dd
    intro i
    exact (congrArg (fun a:SpaceModel→L[ℝ]ℝ=>a (endUnitAxis i)) dd).symm
  have fields:∀ᶠr:ℝ in atTop,Complex.normSq (U r)≠0 ∧ 1+G r (tr r) (tr r)≠0 ∧ clock r (tr r)=1 ∧
      (∀i:Ix3,clock r (V r i)=0) ∧ ∀a b,G r a b=G r b a:=by
    filter_upwards [far,Upos,qp] with r h u g
    exact ⟨u,g,(clocks r h.1).1,(clocks r h.1).2,actualMetric_symmetry H.g H.lorentz (w r)⟩
  have reads(r:ℝ)(hy:x r∈e.target):restMassActualNativeSpatialSectionPull s met (x r)=h (x r) ∧ ∀i:Ix3,(B r (tr r) (V r i))^2≤B r (V r i) (V r i):=by
    let b:=q (x r)
    have inputs:=book b
    obtain ⟨gram,_,cost⟩:=kn_actual_both_original_spatial_Gram_and_mixed_Killing_row_of_the_same_section_pull_to_the_present_marked_end_chart_and_its_true_Dirac_rotation_budget_bounds_all_three_actual_columns A κ met T e (x r) hy smooth ei
      (fun v=>(ac v).contMDiffAt ((A.chart v).open_source.mem_nhds (A.memSource v)))
      (fun v=>(ai v).contMDiffAt ((A.chart v).open_target.mem_nhds ((A.chart v).map_source (A.memSource v))))
      cm inputs.1 inputs.2.1 inputs.2.2
    refine ⟨gram,?_⟩
    intro i
    have price:=cost i
    change (met (w r) (tr r) (V r i))^2≤met (w r) (V r i) (V r i) at price
    rwa [mS r] at price
  obtain ⟨mix,gm⟩:=kn_actual_the_same_true_original_ADM_stationary_quotient_and_Ernst_monopole_force_the_entire_unscaled_horizontal_metric_ray_limit_without_a_separate_bound_on_the_slope_of_the_original_section G tr clock V U D.sameADMMass native.1 fields fone go (far.mono fun r h=>(reads r h.1).2)
  refine ⟨gm.congr' ?_,?_⟩
  · filter_upwards [far] with r hr
    apply congrArg (fun K:SpinRealMatrix=>r^2 • K)
    have pr:= (reads r hr.1).1
    change (fun i j=>B r (V r i) (V r j))=h (x r)
    rw [←mS r]
    exact pr
  · intro i
    apply (mix i).congr
    intro r
    exact congrArg (fun A:ChartBilinear=>A (tr r) (V r i)) (mS r).symm

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_sheet_of_moving_original_ADM_sphere_rays_reads_the_true_horizontal_section_Gram_at_its_measured_mass_scale_and_a_vanishing_genuine_shift_without_any_independent_height_or_boost_assumption
