import integration_tod3.RecoveryActualOriginalSectionDeterminesTheFullTwoSidedPhysicalClockOrbitChartBeforeAnyModel

/-! Compute the original marked slice clock, all three native space
coordinates and the lapse in the genuine section-adapted chart.
Their tangent rows are obtained by differentiation of the same
registered scalar functions, not asserted as coordinate hypotheses. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRotation ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4300000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_the_native_sheared_product_measures_the_original_clock_space_and_lapse
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (u:OrbitSpace H.flow H.outside→ℝ) (q:OrbitSpace H.flow H.outside) (v:SpaceTimeModel) :
    let e:=A.chart q
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let z:=restMassActualProductChartRead W e D.a⁻¹ v
    actualRecoveryOriginalSectionClock H D σ z.val=v 0 ∧
      actualRecoveryOriginalOrbitLapse H u z.val=Real.exp (u (e.symm (restActualGraphProjection v))) ∧
      (restActualGraphProjection v∈e.target→actualRecoveryOriginalNativeOrbitRead H A q z.val=restActualGraphProjection v) := by
  intro e W z
  let p:=e.symm (restActualGraphProjection v)
  let h:=fun a:OrbitSpace H.flow H.outside=>(D.product.symm (σ a)).1
  have qz:H.actualOrbitProjection z=p:=D.orbit (D.a⁻¹*v 0+h p) p
  have org:D.product.symm z=(D.a⁻¹*v 0+h p,p):=D.product.symm_apply_apply _
  have t:actualRecoveryOriginalSectionClock H D σ z.val=D.a*((D.product.symm z).1-(D.product.symm (σ (H.actualOrbitProjection z))).1):=
    actual_recovery_extended_DOC_read_on_its_physical_source H _ _ _
  have n:actualRecoveryOriginalOrbitLapse H u z.val=Real.exp (u (H.actualOrbitProjection z)):=
    actual_recovery_extended_DOC_read_on_its_physical_source H _ _ _
  have x:actualRecoveryOriginalNativeOrbitRead H A q z.val=e (H.actualOrbitProjection z):=
    actual_recovery_extended_DOC_read_on_its_physical_source H _ _ _
  refine ⟨?_,by rw [n,qz],fun hv=>x.trans ((congrArg e qz).trans (e.right_inv hv))⟩
  rw [t,qz,org]
  change D.a*(D.a⁻¹*v 0+h p-h p)=v 0
  rw [add_sub_cancel_right,←mul_assoc,mul_inv_cancel₀ D.a0.ne',one_mul]

omit [IsManifold STModel ∞ M] in
theorem actual_recovery_a_registered_scalar_differential_in_the_true_source_chart_is_the_original_pull
    {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (s:SpaceTimeModel→M) (f:M→SpaceTimeModel)
    (x:M) (y:SpaceTimeModel) (fy:f x=y) (sx:s y=x)
    (fc:ContMDiffAt STModel NativeSpaceTimeModel ∞ f x) (sc:ContMDiffAt NativeSpaceTimeModel STModel ∞ s y)
    (germ:(s ∘ f)=ᶠ[𝓝 x] id) (u:M→V) (b:SpaceTimeModel→V) (diff:DifferentiableAt ℝ b y)
    (reg:(u ∘ s)=ᶠ[𝓝 y] b) (v:SpaceTimeModel) :
    (mfderiv STModel 𝓘(ℝ,V) u x:TVec x→L[ℝ]V) (mfderiv NativeSpaceTimeModel STModel s y v)=fderiv ℝ b y v := by
  have cp:Tendsto f (𝓝 x) (𝓝 y):=fy ▸ fc.continuousAt
  have back:u=ᶠ[𝓝 x] (b ∘ f):=by
    filter_upwards [germ,cp.eventually reg] with z eq same
    exact (congrArg u eq).symm.trans same
  have bd:MDifferentiableAt NativeSpaceTimeModel 𝓘(ℝ,V) b (f x):=fy.symm ▸ diff.mdifferentiableAt
  have ud:MDifferentiableAt STModel 𝓘(ℝ,V) u x:=(bd.comp x (fc.mdifferentiableAt (by simp))).congr_of_eventuallyEq back
  have ds:=mfderiv_comp_apply (I:=NativeSpaceTimeModel) (I':=STModel) (I'':=𝓘(ℝ,V)) y
    (show MDifferentiableAt STModel 𝓘(ℝ,V) u (s y) from sx.symm ▸ ud) (sc.mdifferentiableAt (by simp)) v
  rw [reg.mfderiv_eq,mfderiv_eq_fderiv,sx] at ds
  exact ds.symm

theorem actual_recovery_original_clock_all_spaces_and_lapse_derivatives_on_the_same_native_static_section
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (u:OrbitSpace H.flow H.outside→ℝ) (z:H.actualOutsideOpen) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let q:=H.actualOrbitProjection z
    let e:=A.chart q
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun y:SpaceTimeModel=>(restMassActualProductChartRead W e D.a⁻¹ y).val
    let f:=actualRecoveryExtendDOC H 0 (restMassActualProductChartWrite W e D.a⁻¹)
    let y:=f z.val
    let L:=mfderiv NativeSpaceTimeModel STModel s y
    let N:=fun a:SpaceTimeModel=>Real.exp (u (e.symm (restActualGraphProjection a)))
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target → ContDiffOn ℝ ∞ (u ∘ e.symm) e.target →
    Surjective L ∧ ∀v:SpaceTimeModel,
      (mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) z.val) (L v)=v 0 ∧
      (mfderiv STModel NativeSpaceModel (actualRecoveryOriginalNativeOrbitRead H A q) z.val) (L v)=restActualGraphProjection v ∧
      (mfderiv STModel RModel (actualRecoveryOriginalOrbitLapse H u) z.val) (L v)=fderiv ℝ N y v := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro q e W s f y L N σs es ei us
  obtain ⟨sx,_,target,fc,sc,sur,germ,_⟩:=actual_recovery_a_genuine_smooth_section_produces_all_four_real_coordinate_directions_at_every_original_point H D σ A z σs es ei
  have region:∀ᶠ k:SpaceTimeModel in 𝓝 y,restActualGraphProjection k∈e.target:=(e.open_target.preimage restActualGraphProjection.continuous).eventually_mem target
  have nr:DifferentiableAt ℝ N y:=(((us _ target).contDiffAt (e.open_target.mem_nhds target)).differentiableAt (by simp)).comp y restActualGraphProjection.differentiableAt |>.exp
  have h (v:SpaceTimeModel):=actual_recovery_the_native_sheared_product_measures_the_original_clock_space_and_lapse H D σ A u q v
  refine ⟨sur,?_⟩
  intro v
  have t:=actual_recovery_a_registered_scalar_differential_in_the_true_source_chart_is_the_original_pull s f z.val y rfl sx fc sc germ
    (actualRecoveryOriginalSectionClock H D σ) (axisRead 0) (axisRead 0).differentiableAt (Eventually.of_forall fun a=>(h a).1) v
  have a:=actual_recovery_a_registered_scalar_differential_in_the_true_source_chart_is_the_original_pull s f z.val y rfl sx fc sc germ
    (actualRecoveryOriginalNativeOrbitRead H A q) restActualGraphProjection restActualGraphProjection.differentiableAt
    (region.mono fun k hk=>(h k).2.2 hk) v
  have n:=actual_recovery_a_registered_scalar_differential_in_the_true_source_chart_is_the_original_pull s f z.val y rfl sx fc sc germ
    (actualRecoveryOriginalOrbitLapse H u) N nr (Eventually.of_forall fun a=>(h a).2.1) v
  rw [(axisRead 0).fderiv] at t
  rw [restActualGraphProjection.fderiv] at a
  exact ⟨t,a,n⟩

#print axioms actual_recovery_the_native_sheared_product_measures_the_original_clock_space_and_lapse
#print axioms actual_recovery_a_registered_scalar_differential_in_the_true_source_chart_is_the_original_pull
#print axioms actual_recovery_original_clock_all_spaces_and_lapse_derivatives_on_the_same_native_static_section
end
end EMClassification.Tod3.Recovery