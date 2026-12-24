import TOD2_C30R_ACTUAL_IN_THE_GENUINE_ORIGINAL_HARMONIC_ORBIT_CHART_THE_STATIONARY_QUOTIENT_OF_ANY_SMOOTH_PHYSICAL_CUT_AND_ITS_OWN_ACTUAL_TANGENTS_EQUALS_THE_MARKED_ADM_METRIC_WITHOUT_A_SLOPE_INPUT_M316
import TOD2_C30R_ACTUAL_THE_ZERO_SHIFT_BRANCH_OF_THE_SAME_REGISTERED_ORIGINAL_DIRAC_SECTION_IS_STRICTLY_STATIC_FOR_BOTH_PHYSICAL_METRICS_ON_THE_ENTIRE_TRUE_DOC_WITH_THE_SAME_ORTHOGONAL_CLOCK_M133
import _native_ldh_flux_15.C30RSeatFluxHarmonicMatch

/-! In the *same* original harmonic chart, the height of the true final
horizontal section differentiates to its own optical tilt.  The old
mixed row retains the actual clock shear, even though the stationary
Schur metric cancels it. The canonical transform divides that exact
row by the old positive projective denominator. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix
open Tod4 SpinClifford SpinEnd RestHarmonic StationaryTransform ChartCovariance Recovery
open scoped Topology Matrix BigOperators Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Unlike the Schur quotient, the old physical time/space pairing
retains the derivative of the section's original stationary height. -/
theorem the_same_physical_sections_old_Killing_covector_retains_its_actual_harmonic_clock_shear
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (R:ℝ) (RD:D.cutRadius≤R) (RP:D.productRadius≤R)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (cut:∀y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (x:SpaceModel) (hx:x∈e.target) (hr:R<‖x‖):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let s:=fun y:SpaceModel=>(σ (e.symm y)).val
    let p:=s x
    let T:=D.a⁻¹ • H.T p
    let J:=mfderiv NativeSpaceModel STModel s x
    let y:=restTimeWrittenSlice τ x
    let u:=fun w:SpaceModel=>(D.a⁻¹)⁻¹ * (D.product.symm (σ (e.symm w))).1
    let B:=D.A.toPhysicalChart.metric y
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    H.g p T T=B 0 0 ∧ ∀i:Ix3,
      H.g p T (J (endUnitAxis i))=B 0 i.succ+B 0 0*normCutSpatialPartial u x i:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro s p T J y u B ss ei
  let α:=D.a⁻¹
  let t:=fun q=>(D.product.symm (σ q)).1
  let s₁:=actualRecoveryNativeSectionAdaptedProduct H D σ
  let j:=fun w:E=>(restMassActualProductChartRead s₁ e α w).val
  let s₀:=fun w:E=>(restMassActualProductChartRead D.product e α w).val
  let g:=restMassActualNativeSpacetimeTensorPull j H.g
  let g₀:=restMassActualNativeSpacetimeTensorPull s₀ H.g
  let C:=(restMassActualSameOriginalWholeStationaryShear H τ D R RD).toPhysicalChart
  let z:=restTimeWrittenSlice 0 x
  let a:=restActualGraphTimeShear u z
  let d:=fun i=>normCutSpatialPartial u x i
  have proj:restActualGraphProjection z=x:=rest_actual_graph_projection_slice 0 x
  have ht:restActualGraphProjection a=x:=(rest_mass_actual_graph_time_shear_keeps_true_spatial_projection u z).trans proj
  have tz:restActualGraphProjection z∈e.target:=proj.symm ▸ hx
  have ts:ContMDiff CutModel RModel ∞ t:=contMDiff_fst.comp (D.productInverseSmooth.comp ss)
  have us:ContDiffOn ℝ ∞ u e.target:=
    contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp (ts.comp_contMDiffOn ei))
  have dy:d=fun i=>normCutSpatialPartial u (restActualGraphProjection z) i:=by rw [proj]
  have js:MDifferentiableAt NativeSpaceTimeModel STModel j z:=
    (kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label
      H D σ e z ss ei tz).1.mdifferentiableAt (by simp)
  obtain ⟨evt,cols⟩:=
    kn_actual_on_the_original_zero_section_all_three_spatial_product_columns_are_the_derivatives_of_the_same_given_section_itself H D σ sec e x js
  have time:=kn_actual_the_true_adapted_section_chart_has_the_normalized_original_Killing_field_as_its_own_clock_column_even_away_from_its_zero_section H D σ e z js
  change j z=p at evt
  change mfderiv NativeSpaceTimeModel STModel j z (eAxis 0)=α • H.T (j z) at time
  have trow:g z 0 0=H.g p T T:=by
    change H.g (j z) (mfderiv NativeSpaceTimeModel STModel j z (eAxis 0))
      (mfderiv NativeSpaceTimeModel STModel j z (eAxis 0))=_
    rw [time,evt]
  have mrow(i:Ix3):g z 0 i.succ=H.g p T (J (endUnitAxis i)):=by
    change H.g (j z) (mfderiv NativeSpaceTimeModel STModel j z (eAxis 0))
      (mfderiv NativeSpaceTimeModel STModel j z (eAxis i.succ))=_
    rw [time,cols i,evt]
  have tube:a∈normActualRestPhysicalFarCoordinates R:=by
    change R<‖normOriginalRestDensitySpatialCL a‖
    rw [←rest_mass_actual_harmonic_true_graph_projection_eq_spatial,ht]
    exact hr
  have old:g₀ a=C.metric a:=
    rest_mass_actual_native_product_metric_reads_same_harmonic_fields H τ D R RD RP e cut ei
      ⟨by change restActualGraphProjection a∈e.target; rwa [ht],tube⟩
  have pulled:(actualCoordinatePull (restActualGraphTimeShear u) g₀) z=g z:=
    (rest_mass_actual_native_graph_adapted_tensor_and_spatial_slice D.product t e α
      (inv_ne_zero D.a0.ne') ts D.productSmooth ei H.g).1 tz
  let A:=normRestStationaryShear d
  have read:g z=A.transpose*B*A:=by
    have ax:a=restTimeWrittenSlice (u x) x:=by
      simpa only [zero_add] using rest_actual_graph_time_shear_really_translates u 0 x
    have dom(k:ℝ)(_hk:k∈uIcc τ (u x)):restTimeWrittenSlice k x∈normActualRestPhysicalFarCoordinates R:=by
      change R<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice k x)‖
      rwa [rest_mass_actual_harmonic_slice_density_projection]
    have same:C.metric a=C.metric y:=
      ax ▸ rest_actual_graph_original_metric_constant_along_true_time_fiber C x τ (u x) dom
    rw [←pulled]
    change (actualChartJacobian (restActualGraphTimeShear u) z).transpose*g₀ a*
      actualChartJacobian (restActualGraphTimeShear u) z=_
    rw [rest_actual_graph_time_shear_true_Jacobian u z
      (proj.symm ▸ ((us x hx).contDiffAt (e.open_target.mem_nhds hx)).differentiableAt (by simp)),old,same,←dy] <;> rfl
  have left (k:Ix4):(A.transpose*B) 0 k=B 0 k:=by
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    change 1*B 0 k+(∑i:Ix3,(0:ℝ)*B i.succ k)=B 0 k
    simp
  refine ⟨?_,?_⟩
  · rw [←trow,read,Matrix.mul_apply,Fin.sum_univ_succ]
    change (A.transpose*B) 0 0*1+(∑i:Ix3,(A.transpose*B) 0 i.succ*0)=B 0 0
    simp [left]
  · intro i
    rw [←mrow i,read,Matrix.mul_apply,Fin.sum_univ_succ]
    change (A.transpose*B) 0 0*d i+
      (∑j:Ix3,(A.transpose*B) 0 j.succ*(1:Matrix Ix3 Ix3 ℝ) j i)=B 0 i.succ+B 0 0*d i
    simp [Matrix.one_apply,left,add_comm]

/-- This is the canonical tilt used by the actual seed/flux lemmas,
not another vector on a reselected end. Subtracting the constant
limit of the original physical height changes neither its slope
nor the old stationary one-form. Both useful expressions for the
scalar coefficient come from the same original Ernst denominator. -/
theorem the_true_final_optical_tilt_is_the_derivative_of_its_own_original_harmonic_height_plus_the_physical_shift
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    {Rmark:ℝ} {k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (mark:JointOriginalHarmonicMark H D Rmark k)
    (cut:∀y∈k.target,(D.product (0,k.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (R vInf:ℝ) (RD:D.cutRadius≤R) (RP:D.productRadius≤R) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let J:SpaceModel→(SpaceModel→L[ℝ]E):=fun y=>mfderiv NativeSpaceModel STModel (κ∘k.symm) y
    let v:=fun y=>(D.a⁻¹)⁻¹*(D.product.symm (σ (k.symm y))).1-vInf
    let H₀:=D.A.toPhysicalChart
    let z:=fun y=>restTimeWrittenSlice τ y
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let Er:=fun y=>H₀.ernst ψ (z y)
    let d:=fun y=>Complex.normSq (SwitchedFlux.actualWeakErnstU Er y)
    let f:=fun y=> -(H₀.metric (z y) 0 0)
    let q:=fun y=>1+H₀.metric (z y) 0 0
    let L:=fun y=>Real.sqrt (f y/d y)
    let θ:=fun y=>restActualPhysicalOrbitShift H₀.metric (z y)
    let b:=fun y=>f y/(q y*L y)
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let V:=fun y=>(-(L y)⁻¹) • (fun i:Ix3=>met (κ (k.symm y)) (D.a⁻¹ • H.T (κ (k.symm y)))
      (J y (endUnitAxis i)))
    ContMDiff CutModel STModel ∞ σ →
    ContDiffOn ℝ ∞ v k.target ∧ ∀y∈k.target,R<‖y‖→q y≠0→0<L y→
      0<d y ∧ b y=L y*d y/q y ∧
      V y=b y • (fun i:Ix3=>normCutSpatialPartial v y i+θ y i):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro κ J v H₀ z ψ Er d f q L θ b met V ss
  let u:=fun y:SpaceModel=>(D.a⁻¹)⁻¹*(D.product.symm (σ (k.symm y))).1
  let t:=fun w=>(D.product.symm (σ w)).1
  have ts:ContMDiff CutModel RModel ∞ t:=contMDiff_fst.comp (D.productInverseSmooth.comp ss)
  have ki:ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target:=mark.2.2.1
  have us:ContDiffOn ℝ ∞ u k.target:=
    contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp (ts.comp_contMDiffOn ki))
  refine ⟨us.sub contDiffOn_const,?_⟩
  intro y hy far qn lp
  let p:=κ (k.symm y)
  let T:E:=D.a⁻¹ • H.T p
  let cl:=actualRecoveryOriginalSectionClock H D σ
  let dt:E→L[ℝ]ℝ:=mfderiv STModel RModel cl p
  have one:dt T=1:=
    actual_recovery_original_normalized_section_clock_differential_is_one_before_ANY_model H D σ ss (σ (k.symm y))
  have clockZero(w:OrbitSpace H.flow H.outside):cl (σ w).val=0:=by
    change actualRecoveryExtendDOC H 0 _ (σ w).val=_
    rw [actual_recovery_extended_DOC_read_on_its_physical_source H _ _ (σ w),sec,sub_self,mul_zero]
  have cst:cl∘(κ∘k.symm)=(fun _:SpaceModel=>(0:ℝ)):=funext (fun w=>clockZero (k.symm w))
  have ks:ContMDiff CutModel STModel ∞ κ:=(contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss
  have sj:MDifferentiableAt NativeSpaceModel STModel (κ∘k.symm) y:=
    (ks.contMDiffAt.comp y ((ki y hy).contMDiffAt (k.open_target.mem_nhds hy))).mdifferentiableAt (by simp)
  have smoothCl:MDifferentiableAt STModel RModel cl p:=
    (kn_actual_the_original_clock_of_one_smooth_physical_section_is_smooth_on_the_whole_actual_DOC_before_choosing_an_orbit_chart
      H D σ ss (σ (k.symm y))).mdifferentiableAt (by simp)
  have dcl:(mfderiv NativeSpaceModel RModel (cl∘(κ∘k.symm)) y:SpaceModel→L[ℝ]ℝ)=0:=by
    rw [cst,mfderiv_eq_fderiv,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) y).fderiv] <;> rfl
  have small (i:Ix3):dt (J y (endUnitAxis i))=0:=by
    have same:(mfderiv NativeSpaceModel RModel (cl∘(κ∘k.symm)) y (endUnitAxis i):ℝ)=
        dt (J y (endUnitAxis i)):=
      mfderiv_comp_apply (I:=NativeSpaceModel) (I':=STModel) (I'':=RModel) y smoothCl sj (endUnitAxis i)
    have hzero:(mfderiv NativeSpaceModel RModel (cl∘(κ∘k.symm)) y (endUnitAxis i):ℝ)=0:=by
      calc
        _=(0:SpaceModel→L[ℝ]ℝ) (endUnitAxis i):=congrArg (fun A:SpaceModel→L[ℝ]ℝ=>A (endUnitAxis i)) dcl
        _=0:=rfl
    exact same.symm.trans hzero
  have Ueq:(1-knActualRawPhysicalMarkedErnst H D p)/2=SwitchedFlux.actualWeakErnstU Er y:=by
    change (1-knActualRawPhysicalMarkedErnst H D p)/2=(1-Er y)/2
    have equal:(Er y)=knActualRawPhysicalMarkedErnst H D p:=(mark.2.2.2 σ sec y hy).1
    exact congrArg (fun a:ℂ=>(1-a)/2) equal.symm
  have actual:met p=knActualOriginalSectionTransformedMetricCLM (H.g p) T dt (d y):=by
    change knActualOriginalSectionTransformedMetricCLM (H.g p) T dt
      (Complex.normSq (chiAngle ((1-knActualRawPhysicalMarkedErnst H D p)/2) (Real.pi/2)))=_
    rw [KNConverse.kn_sZero_actual_angle_uses_U,Ueq]
  have pos:0<f y/d y:=Real.sqrt_pos.mp lp
  have dn:d y≠0:=by
    intro h
    rw [h,div_zero] at pos
    exact (lt_irrefl (0:ℝ)) pos
  have fn:f y≠0:=by
    intro h
    rw [h,zero_div] at pos
    exact (lt_irrefl (0:ℝ)) pos
  have dp:0<d y:=(Complex.normSq_nonneg _).lt_of_ne dn.symm
  have vp:HasFDerivAt v (fderiv ℝ u y) y:=
    (((us y hy).contDiffAt (k.open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.sub_const vInf
  have dv(i:Ix3):normCutSpatialPartial v y i=normCutSpatialPartial u y i:=by
    unfold normCutSpatialPartial
    rw [vp.fderiv]
  obtain ⟨old₀,old₁⟩:=the_same_physical_sections_old_Killing_covector_retains_its_actual_harmonic_clock_shear
    H τ D σ sec R RD RP k cut y hy far ss ki
  change H.g p T T=H₀.metric (z y) 0 0 at old₀
  have den:1+H.g p T T=q y:=congrArg (fun e:ℝ=>1+e) old₀
  have sq:(L y)^2=f y/d y:=Real.sq_sqrt pos.le
  have ws:(L y)^2*d y=f y:=(eq_div_iff dn).mp sq
  refine ⟨dp,?_,?_⟩
  · change f y/(q y*L y)=L y*d y/q y
    rw [←ws]
    field_simp [qn,lp.ne'] <;> ring
  · funext i
    have th:f y*θ y i= -(H₀.metric (z y) 0 i.succ):=by
      change f y*((-(H₀.metric (z y) 0 i.succ))/(f y))=_
      field_simp [fn]
    have oldMixed:H.g p T (J y (endUnitAxis i))= -(f y)*(normCutSpatialPartial v y i+θ y i):=by
      have orig:=old₁ i
      change H.g p T (J y (endUnitAxis i))=
        H₀.metric (z y) 0 i.succ+H₀.metric (z y) 0 0*normCutSpatialPartial u y i at orig
      rw [orig,dv i,show H₀.metric (z y) 0 0= -(f y) from (neg_neg _).symm,←neg_neg (H₀.metric (z y) 0 i.succ),←th]
      ring
    let B:ChartBilinear:=H.g p
    let G:ChartBilinear:=met p
    let W:E:=J y (endUnitAxis i)
    have eqG:G=knActualOriginalSectionTransformedMetricCLM B T dt (d y):=actual
    have denB:1+B T T=q y:=den
    have zeroW:dt W=0:=small i
    have oldW:B T W=-(f y)*(normCutSpatialPartial v y i+θ y i):=oldMixed
    have trans:(1+B T T)*(G T W-G T T*dt W)=B T W-B T T*dt W:=by
      rw [eqG]
      exact (kn_actual_the_same_normalized_section_clock_measures_the_exact_entire_time_covector_defect_of_the_intrinsic_rank_without_dividing_by_the_norm_of_the_stationary_field
        B T dt (d y) dn (denB.trans_ne qn) one).2 W
    have transW:q y*G T W=-(f y)*(normCutSpatialPartial v y i+θ y i):=by
      simpa only [denB,zeroW,mul_zero,sub_zero,oldW] using trans
    have mix:met p T (J y (endUnitAxis i))= (-(f y)*(normCutSpatialPartial v y i+θ y i))/(q y):=
      (eq_div_iff qn).mpr ((mul_comm _ _).trans transW)
    change -(L y)⁻¹*met p T (J y (endUnitAxis i))=
      (f y/(q y*L y))*(normCutSpatialPartial v y i+θ y i)
    rw [mix]
    field_simp [qn,lp.ne'] <;> ring

#print axioms the_same_physical_sections_old_Killing_covector_retains_its_actual_harmonic_clock_shear
#print axioms the_true_final_optical_tilt_is_the_derivative_of_its_own_original_harmonic_height_plus_the_physical_shift
end
end EMClassification.Tod3.C30RSeatFlux
