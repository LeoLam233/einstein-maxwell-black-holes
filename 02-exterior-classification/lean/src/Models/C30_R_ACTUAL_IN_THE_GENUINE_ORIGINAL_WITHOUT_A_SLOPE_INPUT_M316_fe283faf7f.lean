import TOD2_FORWARD_KN_ACTUAL_THE_PRESCRIBED_PHYSICAL_SECTION_PRODUCT_HAS_THE_NORMALIZED_ORIGINAL_KILLING_CLOCK_AND_THE_EXACT_THREE_TANGENT_COLUMNS_OF_THE_SAME_TRUE_ZERO_SECTION_M82
import TOD2_FORWARD_KN_ACTUAL_EVERY_NATIVE_SECTION_CHART_OF_THE_ORIGINAL_SMOOTH_GRAPH_HAS_A_REAL_SMOOTH_CLOCK_AND_ITS_TRUE_FOUR_DIFFERENTIALS_AT_EVERY_POINT_NOT_ONLY_THE_CHART_CENTER_M81
import integration_tod3.RestActualNativeLocalMaximalProduction
import integration_tod3.RestActualOriginalNativeProductHarmonicMetric
import integration_tod3.RestActualOriginalOrbitGammaTail

/-! Any smooth actual section of the full DOC has the same old stationary
quotient as the one original harmonic cut.  At every point of the unscaled
true outer chart the section's three actual columns can differ by arbitrary
Killing components. They cancel in the original stationary Schur pairing,
including large first derivatives of the original section's time. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford SpinEnd RestHarmonic StationaryTransform ChartCovariance
open scoped Topology Matrix BigOperators Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11500000
local notation "E" => SpaceTimeModel

private theorem kn_adm_shear_preserves_time_slot_and_horizontal_stationary_quotient (g:FourMatrix) (d:Ix3→ℝ)
    (sym:g.transpose=g):
    let j:=normRestStationaryShear d
    let h:=j.transpose*g*j
    h 0 0=g 0 0 ∧ ∀i k:Ix3,
      (-h 0 0)*h i.succ k.succ+h 0 i.succ*h 0 k.succ=(-g 0 0)*g i.succ k.succ+g 0 i.succ*g 0 k.succ:=by
  intro j h
  have sy(a:Ix4):g a 0=g 0 a:=congrArg (fun K:FourMatrix=>K 0 a) sym
  have l0(k:Ix4):(j.transpose*g) 0 k=g 0 k:=by
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    change 1*g 0 k+(∑i:Ix3,(0:ℝ)*g i.succ k)=g 0 k
    simp
  have ls(i:Ix3)(k:Ix4):(j.transpose*g) i.succ k=d i*g 0 k+g i.succ k:=by
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    change d i*g 0 k+(∑a:Ix3,(1:Matrix Ix3 Ix3 ℝ) a i*g a.succ k)=_
    simp [Matrix.one_apply]
  have r0(i:Ix4):h i 0=(j.transpose*g) i 0:=by
    change ((j.transpose*g)*j) i 0=_
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    change (j.transpose*g) i 0*1+(∑a:Ix3,(j.transpose*g) i a.succ*0)=_
    simp
  have rs(i:Ix4)(k:Ix3):h i k.succ=(j.transpose*g) i 0*d k+(j.transpose*g) i k.succ:=by
    change ((j.transpose*g)*j) i k.succ=_
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    change (j.transpose*g) i 0*d k+(∑a:Ix3,(j.transpose*g) i a.succ*(1:Matrix Ix3 Ix3 ℝ) a k)=_
    simp [Matrix.one_apply]
  have tt:h 0 0=g 0 0:=(r0 0).trans (l0 0)
  refine ⟨tt,?_⟩
  intro i k
  have mix(a:Ix3):h 0 a.succ=g 0 a.succ+g 0 0*d a:=by rw [rs,l0,l0,add_comm]
  have sp(a b:Ix3):h a.succ b.succ=g a.succ b.succ+g 0 b.succ*d a+g 0 a.succ*d b+g 0 0*d a*d b:=by
    rw [rs,ls,ls,sy a.succ]
    ring
  rw [tt,sp,mix,mix]
  ring

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_same_original_harmonic_orbit_chart_reads_the_old_quotient_of_every_true_smooth_section_on_its_actual_tangent_columns_with_arbitrary_section_clock_and_all_time_on_the_same_ADM_tube
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (R:ℝ) (RD:D.cutRadius≤R) (RP:D.productRadius≤R)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (cut:∀y∈e.target,(D.product (0,e.symm y)).val=restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (x:SpaceModel) (hx:x∈e.target) (hr:R<‖x‖):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let s:=fun y:SpaceModel=>(σ (e.symm y)).val
    let q:=s x
    let T:=D.a⁻¹ • H.T q
    let V:=fun i:Ix3=>mfderiv NativeSpaceModel STModel s x (endUnitAxis i)
    let f:= -(H.g q T T)
    let y:=restTimeWrittenSlice τ x
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
      f= -(D.A.toPhysicalChart.metric y 0 0) ∧ ∀i j:Ix3,
        f*H.g q (V i) (V j)+H.g q T (V i)*H.g q T (V j)=restActualPhysicalOrbitMetric D.A.toPhysicalChart.metric y i j:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro s q T V f y ss ei
  let α:=D.a⁻¹
  let t:=fun p=>(D.product.symm (σ p)).1
  let u:=fun w:SpaceModel=>α⁻¹*t (e.symm w)
  let σ₁:=actualRecoveryNativeSectionAdaptedProduct H D σ
  let j:=fun w:E=>(restMassActualProductChartRead σ₁ e α w).val
  let s₀:=fun w:E=>(restMassActualProductChartRead D.product e α w).val
  let g:=restMassActualNativeSpacetimeTensorPull j H.g
  let g₀:=restMassActualNativeSpacetimeTensorPull s₀ H.g
  let C:=(restMassActualSameOriginalWholeStationaryShear H τ D R RD).toPhysicalChart
  let z:=restTimeWrittenSlice 0 x
  let a:=restActualGraphTimeShear u z
  let d:=fun i=>normCutSpatialPartial u x i
  have h₀:restActualGraphProjection z=x:=rest_actual_graph_projection_slice 0 x
  have ht:restActualGraphProjection a=x:=(rest_mass_actual_graph_time_shear_keeps_true_spatial_projection u z).trans h₀
  have tz:restActualGraphProjection z∈e.target:=h₀.symm ▸ hx
  have hd:ContMDiff CutModel RModel ∞ t:=contMDiff_fst.comp (D.productInverseSmooth.comp ss)
  have us:ContDiffOn ℝ ∞ u e.target:=
    contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp (hd.comp_contMDiffOn ei))
  have sy:d=fun i=>normCutSpatialPartial u (restActualGraphProjection z) i:=by rw [h₀]
  have sm:MDifferentiableAt NativeSpaceTimeModel STModel j z:=
    (kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label H D σ e z ss ei tz).1.mdifferentiableAt (by simp)
  obtain ⟨event,columns⟩:=kn_actual_on_the_original_zero_section_all_three_spatial_product_columns_are_the_derivatives_of_the_same_given_section_itself H D σ sec e x sm
  have time:=kn_actual_the_true_adapted_section_chart_has_the_normalized_original_Killing_field_as_its_own_clock_column_even_away_from_its_zero_section H D σ e z sm
  change j z=q at event
  change mfderiv NativeSpaceTimeModel STModel j z (eAxis 0)=α • H.T (j z) at time
  have tim:g z 0 0=H.g q T T:=by
    change H.g (j z) (mfderiv NativeSpaceTimeModel STModel j z (eAxis 0)) (mfderiv NativeSpaceTimeModel STModel j z (eAxis 0))=_
    rw [time,event]
  have mv(i:Ix3):g z 0 i.succ=H.g q T (V i):=by
    change H.g (j z) (mfderiv NativeSpaceTimeModel STModel j z (eAxis 0)) (mfderiv NativeSpaceTimeModel STModel j z (eAxis i.succ))=_
    rw [time,columns i,event]
  have vv(i k:Ix3):g z i.succ k.succ=H.g q (V i) (V k):=by
    change H.g (j z) (mfderiv NativeSpaceTimeModel STModel j z (eAxis i.succ)) (mfderiv NativeSpaceTimeModel STModel j z (eAxis k.succ))=_
    rw [columns i,columns k,event]
  have tube:a∈normActualRestPhysicalFarCoordinates R:=by
    change R<‖normOriginalRestDensitySpatialCL a‖
    rw [←rest_mass_actual_harmonic_true_graph_projection_eq_spatial,ht];exact hr
  have old:g₀ a=C.metric a:=
    rest_mass_actual_native_product_metric_reads_same_harmonic_fields H τ D R RD RP e cut ei ⟨by change restActualGraphProjection a∈e.target; rwa [ht],tube⟩
  have ga:(actualCoordinatePull (restActualGraphTimeShear u) g₀) z=g z:=
    (rest_mass_actual_native_graph_adapted_tensor_and_spatial_slice D.product t e α (inv_ne_zero D.a0.ne') hd D.productSmooth ei H.g).1 tz
  have read:g z=(normRestStationaryShear d).transpose*C.metric y*normRestStationaryShear d:=by
    have xa:a=restTimeWrittenSlice (u x) x:=by simpa only [zero_add] using rest_actual_graph_time_shear_really_translates u 0 x
    have dom(k:ℝ)(_hk:k∈uIcc τ (u x)):restTimeWrittenSlice k x∈normActualRestPhysicalFarCoordinates R:=by
      change R<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice k x)‖
      rwa [rest_mass_actual_harmonic_slice_density_projection]
    have same:C.metric a=C.metric y:=xa ▸ rest_actual_graph_original_metric_constant_along_true_time_fiber C x τ (u x) dom
    rw [←ga]
    change (actualChartJacobian (restActualGraphTimeShear u) z).transpose*g₀ a*actualChartJacobian (restActualGraphTimeShear u) z=_
    rw [rest_actual_graph_time_shear_true_Jacobian u z (h₀.symm ▸ ((us x hx).contDiffAt (e.open_target.mem_nhds hx)).differentiableAt (by simp)),old,same,←sy]
  have Q:=kn_adm_shear_preserves_time_slot_and_horizontal_stationary_quotient (C.metric y) d (C.symmetric y)
  dsimp only at Q
  rw [←read] at Q
  have base:f= -(C.metric y 0 0):=congrArg Neg.neg (tim.symm.trans Q.1)
  refine ⟨base,?_⟩
  intro i k
  change f*H.g q (V i) (V k)+H.g q T (V i)*H.g q T (V k)=(-C.metric y 0 0)*C.metric y i.succ k.succ+C.metric y 0 i.succ*C.metric y 0 k.succ
  rw [←vv,←mv,←mv]
  change (-H.g q T T)*g z i.succ k.succ+g z 0 i.succ*g z 0 k.succ=_
  rw [←tim];exact Q.2 i k

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_original_harmonic_orbit_chart_reads_the_old_quotient_of_every_true_smooth_section_on_its_actual_tangent_columns_with_arbitrary_section_clock_and_all_time_on_the_same_ADM_tube
