import C30RSeatEndsTheActualNormalizedAnnularMaterialWriterOfTheChargedEndIsExactlyItsOriginalScaledGaussianWriterInEveryGenuineReceivingChartAfterOneBoundedCorotatingPhaseR2
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

local notation "Z" => actualNHSpacetimePhase Y

private theorem originalFullFourTensorOnAllNativeVectors (X₀:E→M)(B:MetricField M)(x u v:E):
 chartB (restMassActualNativeSpacetimeTensorPull X₀ B) x u v=
 B (X₀ x) (mfderiv NativeSpaceTimeModel STModel X₀ x u) (mfderiv NativeSpaceTimeModel STModel X₀ x v):=by
 rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
 simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,chartB_axes]
 rfl

theorem the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut
 (X₀ S:E→M)(B:MetricField M)(F:E→E)(x:E)
 (df:DifferentiableAt ℝ F x)(ds:MDifferentiableAt NativeSpaceTimeModel STModel X₀ (F x))
 (same:S=ᶠ[𝓝 x](X₀∘F)):
 restMassActualNativeSpacetimeTensorPull S B x=actualCoordinatePull F (restMassActualNativeSpacetimeTensorPull X₀ B) x:=by
 have v:S x=X₀ (F x):=same.self_of_nhds
 have J:mfderiv NativeSpaceTimeModel STModel S x=
   (mfderiv NativeSpaceTimeModel STModel X₀ (F x)).comp (fderiv ℝ F x):=
   ((ds.hasMFDerivAt.comp x df.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq same).mfderiv
 ext i j
 rw [actual_coordinatePull_chartB F _ x df,originalFullFourTensorOnAllNativeVectors]
 change B (S x) (mfderiv NativeSpaceTimeModel STModel S x (eAxis i)) (mfderiv NativeSpaceTimeModel STModel S x (eAxis j))=_
 rw [v,J]
 rfl

/-- The pulled original tensor is not an auxiliary family picked for its
error estimates. It is the physical metric or Faraday form evaluated on
the actual composed writer at the stated dilation. -/
theorem the_dilated_corotating_original_spacetime_event_reads_its_actual_metric_and_Faraday_form_by_the_true_corotating_jacobian_in_every_genuine_receiving_room
 (J:ℝ→ℝ×C→M)(G:MetricField M)(i k:C)(Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)
 (W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)(sm:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)
 (ic:∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)(inv:∀s y,Γ (Φ (y,s))=Γ y)
 (ε s:ℝ)(ep:0<ε)(p:E)(rp:0<axisRead 1 p)(launch:chargedGaussianAngleProjection p∈(chartAt Y i).target)
 (equal:∀u>0,∀y,Φ (y,s-Real.log u)=Φ (y,-Real.log ε-Real.log u))
 (received:Φ ((chartAt Y i).symm (chargedGaussianAngleProjection p),s-Real.log (axisRead 1 p))∈(chartAt Y k).source)
 (regular:MDifferentiableAt NativeSpaceTimeModel STModel (originalChargedGaussianAngularWriter J k)
    (actualNHDilation ε (actualChargedCorotatingReceiver i k Γ Φ (s,p)))):
 let F:=fun z:E=>actualChargedCorotatingReceiver i k Γ Φ (s,z)
 let Y₀:=originalChargedGaussianAngularWriter J k
 restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent J i Γ Φ ε) G p=
   actualCoordinatePull F (actualCoordinatePull (actualNHDilation ε) (restMassActualNativeSpacetimeTensorPull Y₀ G)) p:=by
 intro F Y₀
 let D:=actualNHDilation ε
 let e:=chartAt Y i;let c:=chartAt Y k
 let ang:=fun z:E=>Φ (e.symm (chargedGaussianAngleProjection z),s-Real.log (axisRead 1 z))
 have hγ:ContinuousAt ang p:=sm.continuous.continuousAt.comp
   (((e.continuousAt_symm launch).comp chargedGaussianAngleProjection.continuous.continuousAt).prodMk
    (continuousAt_const.sub (((axisRead 1).continuous.continuousAt.log rp.ne'))))
 have R:=the_actual_compact_phase_angular_recut_is_jointly_smooth_in_its_original_source_and_receiver_charts_on_each_positive_ratio_window Γ gs W Φ sm ic i k (s,p) rp launch received
 have df:DifferentiableAt ℝ F p:=(R.comp p (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
 have dD:DifferentiableAt ℝ D (F p):=(gnc_actual_four_quadrant_boost_has_true_fderiv ε⁻¹ (F p)).differentiableAt
 have same:originalChargedScaledCorotatingEvent J i Γ Φ ε=ᶠ[𝓝 p]( (Y₀ ∘ D) ∘ F):=by
   filter_upwards [((axisRead 1).continuous.continuousAt.eventually (Ioi_mem_nhds rp)),hγ.eventually (c.open_source.mem_nhds received)] with z hz h
   exact (the_original_corotating_event_of_any_small_actual_dilation_is_literally_the_same_spacetime_event_in_the_bounded_phase_receiving_gaussian_chart J i k Γ Φ inv ε s ep z hz equal h).symm
 have P₁:=the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut (Y₀∘D) _ G F p df (regular.comp _ dD.hasFDerivAt.hasMFDerivAt.mdifferentiableAt) same
 have P₂:=the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut Y₀ (Y₀∘D) G D (F p) dD regular Filter.EventuallyEq.rfl
 rw [P₁]
 change _ * restMassActualNativeSpacetimeTensorPull (Y₀ ∘ D) G (F p) * _= _ * actualCoordinatePull D (restMassActualNativeSpacetimeTensorPull Y₀ G) (F p) * _
 rw [P₂]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut
#print axioms EMClassification.C30RSeatEnds.the_dilated_corotating_original_spacetime_event_reads_its_actual_metric_and_Faraday_form_by_the_true_corotating_jacobian_in_every_genuine_receiving_room
