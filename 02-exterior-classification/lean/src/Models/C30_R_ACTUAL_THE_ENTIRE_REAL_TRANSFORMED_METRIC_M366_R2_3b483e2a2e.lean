import TOD2_C30R_ACTUAL_THE_ORIGINAL_STATIONARY_INPUT_AND_ONE_SMOOTH_TRUE_SECTION_TRANSPORT_BOTH_GLOBAL_TRANSFORMED_MAXWELL_FORMS_AND_ANY_FIRST_FIELD_HCB28516528_M158
import integration_tod3.RestActualOriginalGraphTimeShear

/-! Work at arbitrary Killing time, not just on a zero section.  We differentiate the actual four-dimensional action of the original complete flow on the supplied spatial embedding. Its genuine Jacobian, not a separate tetrad, is then used to pull the complete transformed spacetime metric back to the three section directions and the original stationary generator. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 ChartCovariance SpinEnd SpinClifford RestHarmonic StationaryTransform StationaryRotation PairedGeometry
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11500000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

private theorem kn_actual_polar_slice_separates_the_original_time_and_every_spatial_velocity (v:E):
    restTimeWrittenSlice (v 0) (restActualGraphProjection v)=v:=by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · exact (rest_time_written_slice_reads (v 0) (restActualGraphProjection v) 0).1
  · exact (rest_time_written_slice_reads (v 0) (restActualGraphProjection v) j).2

theorem kn_actual_the_full_time_and_spatial_differential_of_the_original_Killing_action_on_one_section_is_the_pushforward_of_its_genuine_generator_and_its_true_three_section_columns_at_every_time
    (H:ClassificationInput (M:=M) (S:=S)) (s:SpaceModel→M) (k:ℝ) (y:E)
    (sd:MDifferentiableAt NativeSpaceModel STModel s (restActualGraphProjection y)):
    let x:=restActualGraphProjection y
    let w:=s x
    let B:=fun z:E=>H.flow.eval (k*z 0) (s (restActualGraphProjection z))
    let f:=H.flow.eval (k*y 0)
    let K:E→L[ℝ]E:=mfderiv STModel STModel f w
    MDifferentiableAt NativeSpaceTimeModel STModel B y ∧
      ∀v:E,mfderiv NativeSpaceTimeModel STModel B y v=
        K ((k*v 0) • H.T w+mfderiv NativeSpaceModel STModel s x (restActualGraphProjection v)):=by
  intro x w B f K
  have sep:=kn_actual_polar_slice_separates_the_original_time_and_every_spatial_velocity
  have loc:restTimeWrittenSlice (y 0) x=y:=sep y
  have fd:MDifferentiableAt STModel STModel f w:=(H.metric_stationary (k*y 0)).1.contMDiffAt.mdifferentiableAt (by simp)
  have scalar:MDifferentiableAt NativeSpaceTimeModel RModel (fun z:E=>k*z 0) y:=(k • axisRead 0:E→L[ℝ]ℝ).differentiableAt.mdifferentiableAt
  have sp:MDifferentiableAt NativeSpaceTimeModel STModel (s∘restActualGraphProjection) y:=sd.comp y restActualGraphProjection.differentiableAt.mdifferentiableAt
  have bd:MDifferentiableAt NativeSpaceTimeModel STModel B y:=(H.flow_smooth.contMDiffAt.mdifferentiableAt (by simp)).comp y (scalar.prodMk sp)
  let J:E→L[ℝ]E:=mfderiv NativeSpaceTimeModel STModel B y
  have space(v:SpaceModel):J (restSpatialToSpaceTime v)=K (mfderiv NativeSpaceModel STModel s x v):=by
    have eq:B∘restTimeWrittenSlice (y 0)=f∘s:=by
      funext z
      change H.flow.eval (k*restTimeWrittenSlice (y 0) z 0) (s (restActualGraphProjection (restTimeWrittenSlice (y 0) z)))=f (s z)
      rw [rest_actual_graph_projection_slice,(rest_time_written_slice_reads (y 0) z 0).1]
    have bd':MDifferentiableAt NativeSpaceTimeModel STModel B (restTimeWrittenSlice (y 0) x):=loc.symm ▸ bd
    have a:=mfderiv_comp_apply (I:=NativeSpaceModel) (I':=NativeSpaceTimeModel) (I'':=STModel) x bd' (rest_time_written_slice_hasFDerivAt (y 0) x).differentiableAt.mdifferentiableAt v
    rw [mfderiv_eq_fderiv,(rest_time_written_slice_hasFDerivAt (y 0) x).fderiv,loc,eq] at a
    exact a.symm.trans (mfderiv_comp_apply (I:=NativeSpaceModel) (I':=STModel) (I'':=STModel) x fd sd v)
  have time:J (eAxis 0)=k • K (H.T w):=by
    let lt:=fun h:ℝ=>restTimeWrittenSlice h x
    let L:ℝ→L[ℝ]E:=(ContinuousLinearMap.id ℝ ℝ).smulRight (eAxis 0)
    have ld:HasFDerivAt lt L (y 0):=L.hasFDerivAt.add_const (restSpatialToSpaceTime x)
    have bd':MDifferentiableAt NativeSpaceTimeModel STModel B (lt (y 0)):=by rw [show lt (y 0)=y from loc];exact bd
    let c:=fun h:ℝ=>H.flow.eval (k*h) w
    have eq:B∘lt=c:=by
      funext h
      change H.flow.eval (k*restTimeWrittenSlice h x 0) (s (restActualGraphProjection (restTimeWrittenSlice h x)))=H.flow.eval (k*h) w
      rw [rest_actual_graph_projection_slice,(rest_time_written_slice_reads h x 0).1]
    have a:=mfderiv_comp_apply (I:=RModel) (I':=NativeSpaceTimeModel) (I'':=STModel) (y 0) bd' ld.differentiableAt.mdifferentiableAt (1:ℝ)
    rw [eq,mfderiv_eq_fderiv,ld.fderiv] at a
    have ev:L 1=eAxis 0:=one_smul ℝ _
    let Jhat:E→E→L[ℝ]E:=fun z=>mfderiv NativeSpaceTimeModel STModel B z
    have lift:J (eAxis 0)=Jhat (lt (y 0)) (L 1):=
      congrArg₂ (fun (z b:E)=>Jhat z b) (show y=lt (y 0) from loc.symm) ev.symm
    have v:mfderiv RModel STModel c (y 0) (1:ℝ)=k • H.T (f w):=(kn_actual_positively_retimed_original_Killing_flow_really_has_the_rescaled_generator_at_every_real_time_and_event H k w).2 (y 0)
    have j:K (H.T w)=H.T (f w):=stationaryGenerator_pushforward H.flow H.T H.complete_generator (k*y 0) w fd
    exact lift.trans (a.symm.trans (v.trans (congrArg (fun v:E=>k • v) j).symm))
  refine ⟨bd,?_⟩
  intro v
  change J v=_
  calc
    J v=J ((v 0) • eAxis 0+restSpatialToSpaceTime (restActualGraphProjection v)):=congrArg J (sep v).symm
    _=K ((k*v 0) • H.T w+mfderiv NativeSpaceModel STModel s x (restActualGraphProjection v)):=by
      calc _=(v 0) • J (eAxis 0)+J (restSpatialToSpaceTime (restActualGraphProjection v)):=by rw [J.map_add,J.map_smul]
           _=(v 0) • (k • K (H.T w))+K (mfderiv NativeSpaceModel STModel s x (restActualGraphProjection v)):=
             congrArg₂ (fun (a b:E)=>(v 0) • a+b) time (space _)
           _=_:=by
             let a : E := H.T w
             let b : E := mfderiv NativeSpaceModel STModel s x (restActualGraphProjection v)
             change (v 0) • (k • K a)+K b=K ((k*v 0) • a+b)
             calc
               _=((k*v 0) • K a)+K b := by rw [smul_smul,mul_comm (v 0) k]
               _=K ((k*v 0) • a)+K b := by rw [K.map_smul]
               _=_ := (K.map_add _ _).symm

theorem kn_actual_the_genuine_global_transformed_original_metric_is_stationary_in_all_spacetime_directions_for_the_same_complete_Killing_flow_and_the_same_section_even_at_its_ergosurface
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    ContMDiff CutModel STModel ∞ σ →
      KnActualOriginalDOCPhysicalTensorInvariant H (knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro ss
  let d:=fun z:M=>Complex.normSq (chiAngle ((1-knActualRawPhysicalMarkedErnst H D z)/2) (Real.pi/2))
  have old:KnActualOriginalDOCPhysicalTensorInvariant H H.g:=fun t x _ u v=>((H.metric_stationary t).2 x u v).symm
  have empty:KnActualOriginalDOCPhysicalTensorInvariant H 0:=by intro t x hx u v; rfl
  have ww(t:ℝ)(x:M)(hx:x∈H.outside):(d (H.flow.eval t x):ℂ)=(d x:ℂ):=congrArg (fun a:ℂ=>(Complex.normSq (chiAngle ((1-a)/2) (Real.pi/2)):ℂ)) (kn_actual_the_actual_marked_ernst_is_constant_along_the_very_same_original_Killing_flow H D x hx t)
  have inv:=(kn_actual_the_horizontal_rank_built_with_the_real_section_clock_original_metric_and_physical_stationary_vector_carries_an_invariant_complex_spacetime_form_to_an_invariant_physical_form_before_any_null_or_spin_reduction H D σ H.g 0 (fun z=>(d z:ℂ)) old empty ww ss).1
  intro t x hx u v
  let z:=H.flow.eval t x
  let J:=mfderiv STModel STModel (H.flow.eval t) x
  let A:=fun p:M=>knActualOriginalSectionRankCLM (D.a⁻¹ • H.T p) (knActualOriginalSectionPrimitiveCLM (H.g p) (D.a⁻¹ • H.T p) (mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) p) (d p)) (d p)
  have h:=inv t x hx u v
  change (d z:ℂ).re*H.g z (A z (J u)) (A z (J v))-(d z:ℂ).im*0=(d x:ℂ).re*H.g x (A x u) (A x v)-(d x:ℂ).im*0 at h
  change d z*H.g z (A z (J u)) (A z (J v))=d x*H.g x (A x u) (A x v)
  simpa only [Complex.ofReal_re,mul_zero,sub_zero] using h

theorem kn_actual_the_full_polar_chart_of_the_original_stationary_section_pulls_its_own_transformed_metric_back_to_the_zero_slice_physical_tensor_and_its_one_Killing_column_at_every_time
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (s:SpaceModel→M) (k:ℝ) (y:E)
    (sd:MDifferentiableAt NativeSpaceModel STModel s (restActualGraphProjection y))
    (live:s (restActualGraphProjection y)∈H.outside):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let x:=restActualGraphProjection y
    let w:=s x
    let B:=fun z:E=>H.flow.eval (k*z 0) (s (restActualGraphProjection z))
    let g₀:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let K:=fun v:E=>(k*v 0) • H.T w+mfderiv NativeSpaceModel STModel s x (restActualGraphProjection v)
    ContMDiff CutModel STModel ∞ σ → ∀u v:E,
      g₀ (B y) (mfderiv NativeSpaceTimeModel STModel B y u) (mfderiv NativeSpaceTimeModel STModel B y v)=g₀ w (K u) (K v):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro x w B g₀ K ss u v
  have h:=(kn_actual_the_full_time_and_spatial_differential_of_the_original_Killing_action_on_one_section_is_the_pushforward_of_its_genuine_generator_and_its_true_three_section_columns_at_every_time H s k y sd).2
  rw [h u,h v]
  exact kn_actual_the_genuine_global_transformed_original_metric_is_stationary_in_all_spacetime_directions_for_the_same_complete_Killing_flow_and_the_same_section_even_at_its_ergosurface H D σ ss (k*y 0) w live (K u) (K v)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_full_polar_chart_of_the_original_stationary_section_pulls_its_own_transformed_metric_back_to_the_zero_slice_physical_tensor_and_its_one_Killing_column_at_every_time
