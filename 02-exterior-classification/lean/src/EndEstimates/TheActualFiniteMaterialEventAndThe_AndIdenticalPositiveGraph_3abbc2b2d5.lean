import C30RTod6TheOriginalEventAndItsNondegenerateFourMetricProvideTheActualInverseAndBothOpenRoomIsometriesForTheUncutPositiveRindlerPage
import C30RTod6TheSameRealPhysicalTimelikeFiberIsReadTimelikeInEveryRegisteredInteriorChartOfItsOwnSharpCompactDoubleAtEveryParameterWithoutAnotherCausalAssumption
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology Metric Matrix ContinuousLinearMap TopologicalSpace ClassificationInput WedgeEdge Tod3.SpinClifford Tod4 Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.Recovery
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
variable {M S T:Type*}[TopologicalSpace M][ChartedSpace E M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [TopologicalSpace T][T2Space T][ChartedSpace V T][IsManifold CutModel ∞ T]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

private theorem truePositiveWindowConstantUnit6 (B:Cov2)(a:ℝ)(x u v:E):
 chartB (fun z=>a • B z) x u v=a*chartB B x u v:=by
 simp only [chartB_eval,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _;ring

/-- The full spacetime reread between the positively retained solver and
the genuine moving physical regular chart, with the correct time units in
both directions. It is forced by the equality of events of the canonical
product and the recorded four slots of the native graph metric; its local
inverse, original clock and spatial reparametrization are not extra data. -/
theorem c30rTod6_the_retained_original_product_supplies_both_true_spacetime_isometries_from_its_actual_material_event_and_the_original_native_compact_double_tensor_without_a_second_chosen_end_chart
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (A:ActualSpatialMetricAtlas T)(D:ActualFillingNativeADMAtlas A)(P:OpenPartialHomeomorph Q T)
 (s ν β:ℝ)(W:Opens E)(time:E→ℝ)(q:E→Q)(z₀:E)(w₀:z₀∈W):
 letI:=H.actualOrbitChartedSpace
 let Y:=fun z:E=>(N.product (time z,q z)).val
 let B:=fun x:E=>β^2 • restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe s) x
 let p:=q z₀
 let a:=extChartAt CutModel p
 let χ:=fun z:E=>actualAxisRepack.symm (time z,a (q z))
 let G:=D.metricAt ν (P p)
 (∀p y,p∈P.source→y∈P.source→y∈(extChartAt CutModel p).source→
   let h:=extChartAt CutModel p
   P y∈(A.chart (P p)).source ∧ A.chart (P p) (P y)=h y ∧ ∀t:ℝ,
   D.metricAt ν (P p) (actualAxisRepack.symm (t,h y))=c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,h y)))→
 (∀z∈W,q z∈P.source ∧ ContDiffAt ℝ ∞ time z ∧ ContMDiffAt STModel CutModel ∞ q z ∧ IsUnit (B z).det)→
 ∃e:OpenPartialHomeomorph E E,z₀∈e.source ∧ e.source⊆(W:Set E) ∧ (e:E→E)=χ ∧
  (∀z∈e.source,q z∈a.source ∧ P (q z)∈(A.chart (P p)).source ∧ A.chart (P p) (P (q z))=a (q z) ∧
    Y z=c30rSourceRoom N p (χ z) ∧ ContDiffAt ℝ ∞ χ z ∧
    WrittenIsometryAt B (fun x=>β^2 • G x) χ z) ∧
  (∀z∈e.target,ContDiffAt ℝ ∞ e.symm z ∧ WrittenIsometryAt (fun x=>β^2 • G x) B e.symm z):=by
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro Y B p a χ G reg data
 have self:q z₀∈a.source:=mem_extChartAt_source p
 have wnear:∀ᶠ z in 𝓝 z₀,z∈W:=W.isOpen.mem_nhds w₀
 have anear:∀ᶠ z in 𝓝 z₀,q z∈a.source:=(data z₀ w₀).2.2.1.continuousAt ((isOpen_extChartAt_source p).mem_nhds self)
 have around:{z:E|z∈W ∧ q z∈a.source}∈𝓝 z₀:=wnear.and anear
 obtain ⟨S₀,sub,op,base⟩:=_root_.mem_nhds_iff.mp around
 let U:Opens E:=⟨S₀,op⟩
 have inW (z:E)(uz:z∈U):z∈W:=(sub uz).1
 have inA (z:E)(uz:z∈U):q z∈a.source:=(sub uz).2
 have cp:p∈P.source:=(data z₀ w₀).1
 let R:=c30rSourceRoom N p
 have rep(z:E):(actualAxisRepack (χ z))=(time z,a (q z)):=actualAxisRepack.apply_symm_apply _
 have inside(z:E)(uz:z∈U):c30rInsideSource H p (χ z):=by
   change (actualAxisRepack (χ z)).2∈a.target
   rw [rep];exact a.map_source (inA z uz)
 have identity (z:E)(uz:z∈U):Y z=R (χ z):=by
   change (N.product (time z,q z)).val=(N.product ((actualAxisRepack (χ z)).1,a.symm (actualAxisRepack (χ z)).2)).val
   rw [rep,a.left_inv (inA z uz)]
 have smooth (z:E)(uz:z∈U):ContDiffAt ℝ ∞ χ z:=by
   have h:=data z (inW z uz)
   have aq:ContMDiffAt CutModel 𝓘(ℝ,V) ∞ a (q z):=by
     exact contMDiffAt_extChartAt' (by simpa only [a,extChartAt_source] using inA z uz)
   have ac:ContDiffAt ℝ ∞ (a∘q) z:=contMDiffAt_iff_contDiffAt.mp (aq.comp z h.2.2.1)
   exact actualAxisRepack.symm.contDiff.contDiffAt.comp z (h.2.1.prodMk ac)
 have pair(z:E)(uz:z∈U)(v w:E):chartB (fun x=>β^2 • G x) (χ z) (fderiv ℝ χ z v) (fderiv ℝ χ z w)=chartB B z v w:=by
   have ins:=inside z uz
   have rel:Y=ᶠ[𝓝 z]R∘χ:=by
     filter_upwards [U.isOpen.mem_nhds uz] with a ha;exact identity a ha
   have dr:=((c30rSourceRoomSmooth N p (χ z) ins).mdifferentiableAt (by simp)).hasMFDerivAt
   have dc:=((smooth z uz).differentiableAt (by simp)).hasFDerivAt
   have deriv : mfderiv NativeSpaceTimeModel STModel Y z=(mfderiv NativeSpaceTimeModel STModel R (χ z)).comp (fderiv ℝ χ z):=
     ((dr.comp z dc.hasMFDerivAt).congr_of_eventuallyEq rel).mfderiv
   have equal:G (χ z)=c30rGSharpFromOriginal N Qe p s (χ z):=
     (reg p (q z) cp (data z (inW z uz)).1 (inA z uz)).2.2 (time z)
   have localpair(u k:E):chartB G (χ z) u k=chartB (c30rGSharpFromOriginal N Qe p s) (χ z) u k:=by
     simp only [chartB_eval,equal]
   change chartB (fun x=>β^2 • G x) (χ z) (fderiv ℝ χ z v) (fderiv ℝ χ z w)=
     chartB (fun x=>β^2 • restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe s) x) z v w
   rw [truePositiveWindowConstantUnit6,truePositiveWindowConstantUnit6,localpair,c30rTrueSharpChartAllTangentRead N Qe p s (χ z) ins,
     actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings,deriv,identity z uz]
   rfl
 obtain ⟨e,cent,small,read,iso,rev⟩:=
   c30rTod6_the_true_metric_germ_of_a_same_event_four_dimensional_end_reread_produces_its_own_smooth_inverse_and_both_written_isometries
     B (fun x=>β^2 • G x) U χ z₀ base smooth (fun z h=>(data z (inW z h)).2.2.2) pair
 refine ⟨e,cent,fun z h=>inW z (small h),read,?_,rev⟩
 intro z ez;have su:=small ez
 have h:=reg p (q z) cp (data z (inW z su)).1 (inA z su)
 exact ⟨inA z su,h.1,h.2.1,identity z su,smooth z su,iso z ez⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_retained_original_product_supplies_both_true_spacetime_isometries_from_its_actual_material_event_and_the_original_native_compact_double_tensor_without_a_second_chosen_end_chart
