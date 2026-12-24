import C30RSeatEndsTheActualMixedTwoNormalZoomHasAGenuineSmoothSignedSwitchCoordinateInverseAndItsExactPhysicalTimeRowOnEveryOriginalReceivingAngleAtEveryCommonTimeTranslateR3
import C30RSeatEndsTheOriginalOrdinaryGaussianSwitchHasBothTruePhysicalTimeOrientationsInItsGenuineSmoothSignedCoordinateChangeWithTheExactCompensatedAngularAndRadialColumnsR2
import C30RSeatEndsTheGenuineScaledChargedExtremeEndHasAnExplicitInverseInEachInstalledSignedSwitchChartAndReadsTheSamePhysicalEventOnItsWholePositiveRatioWindowR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V" => (ℝ×ℝ×Ω)
local notation "PC" => 𝓘(ℝ,Ω)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]


/-- The true receiving angle on the installed switch is smooth on an
open room (not merely infinitesimally smooth at its center). Both
positive boost charts and the long extreme time scaling use these
same two genuine angular charts and the same original flow. -/
theorem c30r_the_true_compensated_spatial_angle_of_any_installed_power_receiver_is_smooth_on_its_whole_open_four_dimensional_overlap
 (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(P:StationaryFlow C)
 (flow:ContMDiff (RModel.prod PC) PC ∞ (fun v:ℝ×C=>P.eval v.1 v.2))
 (a θ:OpenPartialHomeomorph C Ω)(ab:ContMDiffOn PC PC ∞ a.symm a.target)
 (θf:ContMDiffOn PC PC ∞ θ θ.source)
 (clock actionTime gap:E→ℝ)(foot:E→Ω)
 (cs:ContDiff ℝ ∞ clock)(ts:ContDiff ℝ ∞ actionTime)(gs:ContDiff ℝ ∞ gap)(as':ContDiff ℝ ∞ foot)
 (z:E)(aZ:foot z∈a.target)(old:P.eval (actionTime z) (a.symm (foot z))∈θ.source):
 ∃O:Set E,IsOpen O ∧ z∈O ∧
   ContDiffOn ℝ ∞ (fun w:E=>actualAxisRepack.symm (clock w,L (gap w,θ (P.eval (actionTime w) (a.symm (foot w)))))) O:=by
 let label:=fun w:E=>P.eval (actionTime w) (a.symm (foot w))
 have lc:ContinuousAt label z:=flow.continuous.continuousAt.comp (ts.continuous.continuousAt.prodMk
   ((a.symm.continuousAt aZ).comp as'.continuous.continuousAt))
 have near:∀ᶠ w in 𝓝 z,foot w∈a.target ∧ label w∈θ.source:= Filter.Eventually.and
   (as'.continuous.continuousAt.eventually (a.open_target.mem_nhds aZ))
   (lc.eventually (θ.open_source.mem_nhds old))
 obtain ⟨O,all,op,atZ⟩:=mem_nhds_iff.mp near
 refine ⟨O,op,atZ,?_⟩
 intro w hw
 obtain ⟨ha,hθ⟩:=all hw
 have ag:=actualMixedSmoothReceivingCompensatedAngularReader P flow a θ ab θf (actionTime w) (foot w) ha hθ
 let reader:=fun v:ℝ×Ω=>θ (P.eval v.1 (a.symm v.2))
 let inputs:=fun v:E=>(actionTime v,foot v)
 have ag':ContDiffAt ℝ ∞ reader (inputs w):=ag
 have ii:ContDiffAt ℝ ∞ inputs w:=(ts.prodMk as').contDiffAt
 have comp:ContDiffAt ℝ ∞ (reader∘inputs) w:=ag'.comp w ii
 have written:ContDiffAt ℝ ∞ (fun v:E=>θ (label v)) w:=comp
 have spatial:ContDiffAt ℝ ∞ (fun v:E=>L (gap v,θ (label v))) w:=L.contDiff.contDiffAt.comp w (gs.contDiffAt.prodMk written)
 exact (actualAxisRepack.symm.contDiff.contDiffAt.comp w (cs.contDiffAt.prodMk spatial)).contDiffWithinAt

theorem c30r_all_nondegenerate_boost_receivers_of_the_actual_installed_end_have_a_single_open_smooth_material_rechart_for_either_clock_orientation
 (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(P:StationaryFlow C)
 (flow:ContMDiff (RModel.prod PC) PC ∞ (fun v:ℝ×C=>P.eval v.1 v.2))
 (a θ:OpenPartialHomeomorph C Ω)(ab:ContMDiffOn PC PC ∞ a.symm a.target)
 (θf:ContMDiffOn PC PC ∞ θ θ.source)
 (side g ε T σ:ℝ)(center:Ω)(z:E):
 let R:=c30rTod5CanonicalTravelSlots
 let angle:=fun w:E=>center+ε • (R w).2.2
 angle z∈a.target→P.eval (-(R z).1) (a.symm (angle z))∈θ.source→
 (∃O:Set E,IsOpen O ∧ z∈O ∧ ContDiffOn ℝ ∞ (actualOrdinaryOrientedRatioInverse L side g ε T σ center P a θ) O) ∧
 (∃O:Set E,IsOpen O ∧ z∈O ∧ ContDiffOn ℝ ∞ (actualMixedCorotatingSignedRatioInverse L side g ε T center P a θ) O):=by
 intro R angle az old
 have sR:ContDiff ℝ ∞ R:=R.contDiff
 have t:(ContDiff ℝ ∞ fun w:E=>(R w).1):=contDiff_fst.comp sR
 have r:(ContDiff ℝ ∞ fun w:E=>(R w).2.1):=contDiff_fst.comp (contDiff_snd.comp sR)
 have feet:ContDiff ℝ ∞ (fun w:E=>(R w).2.2):=contDiff_snd.comp (contDiff_snd.comp sR)
 have m:ContDiff ℝ ∞ (fun w:E=>ε • (R w).2.2):=(contDiff_const (c:=ε)).smul feet
 have ang:ContDiff ℝ ∞ angle:=(contDiff_const (c:=center)).add m
 have gap:ContDiff ℝ ∞ (fun w:E=>side*g*ε*((R w).2.1-1/4)):=contDiff_const.mul (r.sub contDiff_const)
 exact ⟨c30r_the_true_compensated_spatial_angle_of_any_installed_power_receiver_is_smooth_on_its_whole_open_four_dimensional_overlap L P flow a θ ab θf _ _ _ angle (contDiff_const.add (contDiff_const.mul t)) t.neg gap ang z az old,
   c30r_the_true_compensated_spatial_angle_of_any_installed_power_receiver_is_smooth_on_its_whole_open_four_dimensional_overlap L P flow a θ ab θf _ _ _ angle (contDiff_const.add t) t.neg gap ang z az old⟩

theorem c30r_the_extreme_charged_receiver_has_an_actual_open_four_dimensional_smooth_rechart_on_the_same_true_large_time_window
 (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(P:StationaryFlow C)
 (flow:ContMDiff (RModel.prod PC) PC ∞ (fun v:ℝ×C=>P.eval v.1 v.2))
 (k:C)(θ:OpenPartialHomeomorph C Ω)(θf:ContMDiffOn PC PC ∞ θ θ.source)
 (side g ε σ:ℝ)(z:E):
 let R:=c30rTod5CanonicalTravelSlots
 let a:=chartAt Ω k
 let T:=fun w:E=>σ*(R w).1/ε
 (R z).2.2∈a.target→P.eval (-(σ*T z)) (a.symm (R z).2.2)∈θ.source→
 ∃O:Set E,IsOpen O ∧ z∈O ∧ ContDiffOn ℝ ∞ (actualChargedExtremeSignedSwitchInverse L σ side g ε P θ k) O:=by
 intro R a T az old
 have sR:ContDiff ℝ ∞ R:=R.contDiff
 have ts:ContDiff ℝ ∞ T:=by exact (contDiff_const.mul (contDiff_fst.comp sR)).div_const _
 have rs:ContDiff ℝ ∞ (fun w:E=>(R w).2.1):=contDiff_fst.comp (contDiff_snd.comp sR)
 have angle:ContDiff ℝ ∞ (fun w:E=>(R w).2.2):=contDiff_snd.comp (contDiff_snd.comp sR)
 exact c30r_the_true_compensated_spatial_angle_of_any_installed_power_receiver_is_smooth_on_its_whole_open_four_dimensional_overlap L P flow a θ (contMDiffOn_chart_symm (I:=PC)) θf T (fun w=> -(σ*T w)) (fun w=>side*g*ε*((R w).2.1-1/4)) (fun w=>(R w).2.2) ts (contDiff_const.mul ts).neg (contDiff_const.mul (rs.sub contDiff_const)) angle z az old
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30r_all_nondegenerate_boost_receivers_of_the_actual_installed_end_have_a_single_open_smooth_material_rechart_for_either_clock_orientation
#print axioms EMClassification.C30RSeatEnds.c30r_the_extreme_charged_receiver_has_an_actual_open_four_dimensional_smooth_rechart_on_the_same_true_large_time_window
