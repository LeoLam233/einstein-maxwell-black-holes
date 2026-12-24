import integration_tod3.RestActualNativeSectionFrameRank
import TOD6_OTHER_END_ACTUAL_C30R_THE_REGISTERED_ORIGINAL_STATIONARY_PRODUCT_ITSELF_PAYS_ITS_EXACT_TIME_AND_THREE_PHYSICAL_PROJECTION_COLUMNS_FOR_ANY_SMOOTH_SECTION_IN_AN_ARBITRARY_RECEIVING_CHART_R5
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4 Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci
noncomputable section
set_option autoImplicit false
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Derivative of the *actual* physical action, not an asserted
decomposition of a Killing field into convenient frame columns. The
angular path may move, and its derivative is taken in the very same
angular parameters as the radius-preserving original action. The real
flow time is `s`; the clock in a reversed ordinary material collar is
`ζ*s` with `ζ=-1`. -/
theorem the_same_original_stationary_action_moving_the_true_material_angle_at_the_zero_time_reference_gives_the_exact_signed_killing_column_in_every_original_spacetime_chart
    (H:ClassificationInput (M:=M) (S:=S)) (j:SpaceTimeModel→M) (x:SpaceModel)
    (ζ:ℝ) (g:ℝ→SpaceModel) (g₀:g 0=x) (gd:DifferentiableAt ℝ g 0)
    (js:ContMDiffAt NativeSpaceTimeModel STModel ∞ j (restTimeWrittenSlice 0 x))
    (a:M) (ha:j (restTimeWrittenSlice 0 x)∈(extChartAt STModel a).source)
    (action:(fun s:ℝ=>H.flow.eval s (j (restTimeWrittenSlice 0 x)))=ᶠ[𝓝 0]
      fun s:ℝ=>j (restTimeWrittenSlice (ζ*s) (g s))):
    let p:=j (restTimeWrittenSlice 0 x);let z:=restTimeWrittenSlice 0 x
    let D:=fderiv ℝ (extChartAt STModel a ∘ j) z
    chartForward a p (H.T p)=ζ • D (eAxis 0)+D (restSpatialToSpaceTime (fderiv ℝ g 0 1)):=by
  intro p z D
  let e:=extChartAt STModel a
  let orbit:=fun s:ℝ=>H.flow.eval s p
  let track:=fun s:ℝ=>restTimeWrittenSlice (ζ*s) (g s)
  have p₀:orbit 0=p:=H.flow.zero p
  have tz:track 0=z:=by change restTimeWrittenSlice (ζ*0) (g 0)=_; rw [mul_zero,g₀]
  let m:ℝ→L[ℝ]SpaceTimeModel:=(ContinuousLinearMap.id ℝ ℝ).smulRight (ζ • eAxis 0)
  let L:=m+restSpatialToSpaceTime.comp (fderiv ℝ g 0)
  have trackEq:track=(fun s:ℝ=>m s+restSpatialToSpaceTime (g s)):=by
    funext v
    change (ζ*v) • eAxis 0+restSpatialToSpaceTime (g v)=
      v • (ζ • eAxis 0)+restSpatialToSpaceTime (g v)
    rw [smul_smul,mul_comm v ζ]
  have dtrack:HasFDerivAt track L 0:=by
    rw [trackEq]
    exact m.hasFDerivAt.add (restSpatialToSpaceTime.hasFDerivAt.comp 0 gd.hasFDerivAt)
  have ec:ContMDiffAt STModel NativeSpaceTimeModel ∞ e p:=contMDiffAt_extChartAt'
    (by simpa only [e,extChartAt_source] using ha)
  have jj:DifferentiableAt ℝ (e∘j) z:=
    (contMDiffAt_iff_contDiffAt.mp (ec.comp z js)).differentiableAt (by simp)
  have phys:HasFDerivAt ((e∘j)∘track) (D.comp L) 0:=by
    have inr:HasFDerivAt (e∘j) D (track 0):=tz.symm ▸ jj.hasFDerivAt
    exact inr.comp 0 dtrack
  have germ:(e∘orbit)=ᶠ[𝓝 0] (e∘j)∘track:=action.fun_comp e
  have ec₀:ContMDiffAt STModel NativeSpaceTimeModel ∞ e (orbit 0):=p₀.symm ▸ ec
  have oc:MDifferentiableAt RModel STModel orbit 0:=
    (H.complete_generator p).1.contMDiffAt.mdifferentiableAt (by simp)
  have fd:=mfderiv_comp 0 (ec₀.mdifferentiableAt (by simp)) oc
  rw [mfderiv_eq_fderiv] at fd
  have read:mfderiv RModel STModel orbit 0 (1:ℝ)=H.T (orbit 0):=(H.complete_generator p).2 0
  have genuine:fderiv ℝ (e∘orbit) 0 1=chartForward a p (H.T p):=by
    rw [fd];change chartForward a (orbit 0) (mfderiv RModel STModel orbit 0 (1:ℝ))=_
    rw [read,p₀]
  rw [←genuine,germ.fderiv_eq,phys.fderiv]
  change D ((1:ℝ) • (ζ • eAxis 0)+restSpatialToSpaceTime (fderiv ℝ g 0 1))=_
  rw [one_smul,map_add,map_smul]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_original_stationary_action_moving_the_true_material_angle_at_the_zero_time_reference_gives_the_exact_signed_killing_column_in_every_original_spacetime_chart
