import C30RSeatEndsTheRegularFourDimensionalMaterialWriterOfAnUntouchedOriginalEndDeterminesItsActualSmoothInvertibleClockAndOrbitCoordinateChangeInsideAnyNativeOldRoomOnItsWholeGermR4
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod4 ClassificationInput Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)
/-- The smoothness hypothesis is neighbourhood-wise, so every order
holds on the same open set; it is not inferred from smoothness at
one point by changing the neighbourhood for each differentiability order. -/
theorem a_genuine_neighbourhood_of_smooth_original_retained_spacetime_events_in_the_same_clock_product_has_an_actual_open_spatial_and_time_change_of_class_C_infinity_everywhere
 (N:RestActualOriginalPhysicalEndReceipt H τ)(X:E→M)(t:E→ℝ)(q:E→Q)(p:Q)(z:E)
 (sm:∀ᶠ w in 𝓝 z,ContMDiffAt STModel STModel ∞ X w)
 (same:X=ᶠ[𝓝 z]fun w:E=>(N.product (t w,q w)).val):
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 let e:=extChartAt CutModel p
 let F:=fun w:E=>actualAxisRepack.symm (t w,e (q w))
 q z∈e.source→∃U:Set E,IsOpen U ∧ z∈U ∧ ContDiffOn ℝ ∞ F U ∧
 ∀w∈U,q w∈e.source ∧ X w=(N.product (t w,q w)).val:=by
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
 intro e F near
 let Y:=fun w:E=>N.product (t w,q w)
 have pair:∀ᶠ w in 𝓝 z,ContMDiffAt STModel (RModel.prod CutModel) ∞ (fun v:E=>(t v,q v)) w:=by
   filter_upwards [sm,same.eventuallyEq_nhds] with w sw ew
   have ys:ContMDiffAt STModel STModel ∞ Y w:=by
     apply (ContMDiffAt.subtypeVal_comp_iff (I:=STModel) (I':=STModel) H.actualOutsideOpen Y w).mp
     exact sw.congr_of_eventuallyEq ew.symm
   have both:=N.productInverseSmooth.contMDiffAt.comp w ys
   simpa only [Function.comp_def,Y,Equiv.symm_apply_apply] using both
 have qmem:∀ᶠ w in 𝓝 z,q w∈e.source:=(contMDiffAt_snd.comp z pair.self_of_nhds).continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds near)
 have yes:∀ᶠ w in 𝓝 z,ContDiffAt ℝ ∞ F w ∧ q w∈e.source ∧ X w=(N.product (t w,q w)).val:=by
   filter_upwards [pair,qmem,same] with w h hw he
   have tt:ContMDiffAt STModel RModel ∞ t w:=contMDiffAt_fst.comp w h
   have qs:ContMDiffAt STModel CutModel ∞ q w:=contMDiffAt_snd.comp w h
   have ec:ContMDiffAt CutModel 𝓘(ℝ,SpaceModel) ∞ e (q w):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using hw)
   exact ⟨actualAxisRepack.symm.contDiff.contDiffAt.comp w ((contMDiffAt_iff_contDiffAt.mp tt).prodMk (contMDiffAt_iff_contDiffAt.mp (ec.comp w qs))),hw,he⟩
 obtain ⟨U,sub,op,hz⟩:=mem_nhds_iff.mp yes
 exact ⟨U,op,hz,fun w hw=>(sub hw).1.contDiffWithinAt,fun w hw=>(sub hw).2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_genuine_neighbourhood_of_smooth_original_retained_spacetime_events_in_the_same_clock_product_has_an_actual_open_spatial_and_time_change_of_class_C_infinity_everywhere
