import C30RTod6TheGenuineClosedShouldersOfEveryOrdinaryAndMixedPositiveEndKeepTheirMeasuredMovingAngularMetricTheirOriginalRadialUnitsAndBothComparisonSignsOnTheSameParameterSolve
import C30RTod6OnlyTheGenuineAngularCapDomainDeterminesItsPhysicalTensorAndEveryTrueSwitchTraceEvenWhenOffChartCoordinateRepresentativesAreChanged
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds Tod3.StationaryTransform Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
universe uI
variable {M U E : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ:ℝ}
variable {K : Set (C30RBase H)} {d : C30RBase H→ℝ} {T : Type*} {I:Type uI} [Fintype I]
variable {A : ActualFillingOriginalInteriorAndTerminalCharts (fun q:K=>d q.val) (C30RBase H) T E}
variable {L : (ℝ×E)≃L[ℝ]SpaceModel} {band : Set ℝ}
variable {R : C30RTod5ActualSameTruncationShellRoster A L I}
variable {N:RestActualOriginalPhysicalEndReceipt H τ}{Qe:ActualNormalizedErnstPotentials H}
local notation "Q" => C30RBase H

def c30rTod6OriginalActualBookOfTheSameRawAndRepresentedCap
  (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
  (P:C30RTod5OriginalAngularCapSeed R band) : C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band :=
  P.producesIntrinsicCaps.toOriginalEndModelBook N Qe W.native W.nativeEnter W.time W.timeSmooth
    W.timeRead W.timeFuture W.one W.band W.norm W.endClock

/-- Both books see the very same named raw original metric and scalar cutoff. Equality
of the two terminal representatives on their real target, not an equality off-chart,
therefore identifies the blend in every chart at this true switch point. -/
theorem c30rTod6_the_actual_switch_of_two_physically_identical_cap_representatives_has_the_same_four_tensor_in_every_real_receiving_chart
  (W W':C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
  (old old':Bool×Q)(term term' j:T)(anchor:Bool×Q)(s:ℝ)(hs:s∈band)
  (h:EqOn (W.model j s) (W'.model j s) ((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).target)
  (x:ActualFillingDouble (fun q:K=>d q.val))(active:x∈R.physicalRoom (.switch j anchor))
  (i:C30RTod5SignedFillIndex H T)(hi:x∈((A.closedWrittenDoubleCover.repackNative L).chart i).source):
  let C:=A.closedWrittenDoubleCover.repackNative L
  (W.actualWholePhysicalFill old term).actualTensor s i (C.chart i x)=
   (W'.actualWholePhysicalFill old' term').actualTensor s i (C.chart i x):=by
 intro C
 let n:C30RTod5SignedFillIndex H T:=.inr j
 have hx:x∈(C.chart n).source:=R.physicalRoom_home (.switch j anchor) active
 have hm:=h ((C.chart n).map_source hx)
 have a:=W.the_actual_measured_switch_reads_the_canonical_old_anchor_model_and_scalar_cutoff_on_all_its_true_spatial_points old term j anchor s hs x active
 have b:=W'.the_actual_measured_switch_reads_the_canonical_old_anchor_model_and_scalar_cutoff_on_all_its_true_spatial_points old' term' j anchor s hs x active
 have eq:(W.actualWholePhysicalFill old term).actualTensor s n (C.chart n x)=
    (W'.actualWholePhysicalFill old' term').actualTensor s n (C.chart n x):=by
   rw [a,b,hm]
 have ca:=(W.actualWholePhysicalFill old term).glued_covariance hs i n x ⟨hi,hx⟩
 have cb:=(W'.actualWholePhysicalFill old' term').glued_covariance hs i n x ⟨hi,hx⟩
 rw [ca,cb,eq]

end
end EMClassification.Tod4
namespace EMClassification.Tod4
open C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Matrix Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
universe uI
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}{I:Type uI}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][Fintype I]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
set_option backward.isDefEq.respectTransparency false

open Tod3.StationaryTransform
theorem c30rTod6_the_real_closed_shoulder_keeps_the_same_frame_limit_price_and_both_curvatures_when_only_off_target_cap_values_change
 {K:Set Q}{d:Q→ℝ}{L₀:(ℝ×Ω)≃L[ℝ]SpaceModel}
 {A₀:ActualFillingOriginalInteriorAndTerminalCharts (fun q:K=>d q.val) Q (Σ i,Y i) Ω}
 {R₀:C30RTod5ActualSameTruncationShellRoster A₀ L₀ I}{band:Set ℝ}
 {N:RestActualOriginalPhysicalEndReceipt H τ}{Qe:ActualNormalizedErnstPotentials H}
 (W W':C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A₀ L₀ R₀ band)
  (old old':Bool×Q)(term term' j:Σ i,Y i)(anchor:Bool×Q)(s:ℝ)(hs:s∈band)
  (same:EqOn (W.model j s) (W'.model j s) ((A₀.closedWrittenDoubleCover.repackNative L₀).chart (.inr j)).target)
  {i:I}(e:OpenPartialHomeomorph Q (ℝ×Y i))
  (x:ActualFillingDouble (fun q:K=>d q.val))(active:x∈R₀.physicalRoom (.switch j anchor))
  (ε b pwr m M₀:ℝ)(lim:Y i→Ω→Cov2)
  (fr:C30RTod6OneTruePositiveClosedSwitchWithItsOriginalMovingLimit (H:=H) (K:=K) (d:=d) (A:=A₀) (L:=L₀) (R:=R₀) W old term e x s ε b pwr m M₀ lim):
  C30RTod6OneTruePositiveClosedSwitchWithItsOriginalMovingLimit (H:=H) (K:=K) (d:=d) (A:=A₀) (L:=L₀) (R:=R₀) W' old' term' e x s ε b pwr m M₀ lim:=by
 classical
 obtain ⟨k,center,f,z,σ,G,ep,zp,sign,scale,home,base,inv,sm,clock,metric,jet,powers⟩:=fr
 let C:=A₀.closedWrittenDoubleCover.repackNative L₀
 let n:C30RTod5SignedFillIndex H (Σ i,Y i):=.inr ⟨i,k⟩
 let space:=fun v:SpaceTimeModel=>(actualAxisRepack (f v)).2
 have cz:space z=C.chart n x:=by
   change (actualAxisRepack (f z)).2=C.chart n x
   rw [base,ContinuousLinearEquiv.apply_symm_apply]
 have dF:ContinuousAt f z:=by
   obtain ⟨V,Vo,Vz,v⟩:=sm
   exact (v.contDiffAt (Vo.mem_nhds Vz)).continuousAt
 have cs:ContinuousAt space z:=continuous_snd.continuousAt.comp (actualAxisRepack.continuous.continuousAt.comp dF)
 let V:Set (ActualFillingDouble (fun q:K=>d q.val)):=R₀.physicalRoom (.switch j anchor) ∩ (C.chart n).source
 have vo:IsOpen V:=(R₀.physicalRoom_open (.switch j anchor)).inter (C.chart n).open_source
 let O: Set SpaceModel:=(C.chart n) '' V
 have op:IsOpen O:=(C.chart n).isOpen_image_of_subset_source vo (fun _ h=>h.2)
 have ne:∀ᶠ v in 𝓝 z,space v∈O:=cs (op.mem_nhds (show space z∈O from ⟨x,⟨active,home⟩,cz.symm⟩))
 refine ⟨k,center,f,z,σ,G,ep,zp,sign,scale,home,base,inv,sm,clock,?_,jet,powers⟩
 apply metric.trans
 filter_upwards [ne] with v local'
 obtain ⟨y,hy,atY⟩:=local'
 have eq:=c30rTod6_the_actual_switch_of_two_physically_identical_cap_representatives_has_the_same_four_tensor_in_every_real_receiving_chart W W' old old' term term' j anchor s hs same y hy.1 n hy.2
 let J:=actualChartJacobian f v
 change ε⁻¹^2 • (J.transpose*(W.actualWholePhysicalFill old term).actualTensor s n (space v)*J)=
       ε⁻¹^2 • (J.transpose*(W'.actualWholePhysicalFill old' term').actualTensor s n (space v)*J)
 rw [←atY,eq]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_switch_of_two_physically_identical_cap_representatives_has_the_same_four_tensor_in_every_real_receiving_chart
#print axioms EMClassification.Tod4.c30rTod6_the_real_closed_shoulder_keeps_the_same_frame_limit_price_and_both_curvatures_when_only_off_target_cap_values_change
