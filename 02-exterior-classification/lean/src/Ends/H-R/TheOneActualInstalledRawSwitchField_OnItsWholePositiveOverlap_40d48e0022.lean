import C30RSeatEndsTheCanonicalRawTensorInEveryActualPositiveSignedSwitchEqualsThePhysicalPullbackOnTheEntireSpaceTimeGermAtEveryParameterAndInEveryTrueScaledChartR3

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S J F:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][NormedAddCommGroup F][NormedSpace ℝ F]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}{K:Set (C30RBase H)}{d:K→ℝ}

/-- The actual signed room map is differentiable at any real time on
its genuine open core overlap, not just on the time-zero section. -/
private theorem actualSignedRawWriterDifferentiable
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) J F)
    (L:(ℝ×F)≃L[ℝ]SpaceModel)
    (read:letI:=H.actualOrbitChartedSpace; ∀ p q,q∈(A.core p).source→
      q.val∈(extChartAt CutModel p).source ∧ L (A.core p q)=(extChartAt CutModel p) q.val)
    (i:C30RTod5SignedFillIndex H J)(b:Bool)(p:C30RBase H)(x:ActualFillingDouble d)(z:E):
    let C:=A.closedWrittenDoubleCover.repackNative L
    x∈(C.chart i).source→x∈(C.chart (.inl (b,p))).source→
    (actualAxisRepack z).2=C.chart i x→
    MDifferentiableAt STModel STModel (c30rTod5TrueOriginalSpacetimeWriterOfSignedRoom N C i) z:=by
  letI:=H.actualOrbitChartedSpace
  intro C hs hp wr
  let y:=C.chart i x
  let V:=c30rTod5TrueOriginalSpacetimeWriterOfSignedRoom N C i
  let j:C30RTod5SignedFillIndex H J:=.inl (b,p)
  let X:=c30rSourceRoom N p
  let f:=C.trueTransition i j
  let F':=c30rTod5StationaryLiftOfOriginalSpatialChange f
  let e:=extChartAt CutModel p
  have native (w:ActualFillingDouble d)(W:w∈(C.chart j).source):
      w.val.2.val∈e.source ∧ C.chart j w=e w.val.2.val:=by
    have w':w∈(A.writtenDoubleChart j).source:=by
      change w∈(A.closedWrittenDoubleCover.repackNativeChart L j).source at W
      rwa [A.closedWrittenDoubleCover.repackNativeChart_source L j] at W
    exact read p _ w'.1
  obtain ⟨yij,_⟩:=C.true_transition_reads_the_same_point i j x hs hp
  have df:DifferentiableAt ℝ f (actualAxisRepack z).2:=by
    rw [wr]
    exact ((C.true_transition_smooth i j).contDiffAt ((C.true_transition_domain_open i j).mem_nhds yij)).differentiableAt (by simp)
  obtain ⟨dF,jac⟩:=c30rTod5_the_original_stationary_spatial_change_has_its_exact_time_block_jacobian f z df
  have fx:(actualAxisRepack (F' z)).2=f y:=by
    change (actualAxisRepack (actualAxisRepack.symm ((actualAxisRepack z).1,f (actualAxisRepack z).2))).2=_
    rw [ContinuousLinearEquiv.apply_symm_apply,wr]
  have inside:c30rInsideSource H p (F' z):=by
    change (actualAxisRepack (F' z)).2∈e.target
    rw [fx,show f y=C.chart j x from (C.true_transition_reads_the_same_point i j x hs hp).2,(native x hp).2]
    exact e.map_source (native x hp).1
  have xd:= (c30rSourceRoomSmooth N p (F' z) inside).mdifferentiableAt (by simp)
  have pr:ContinuousAt (fun z:E=>(actualAxisRepack z).2) z:=
    (continuous_snd.comp actualAxisRepack.continuous).continuousAt
  have nearby:∀ᶠ w:E in 𝓝 z,(actualAxisRepack w).2∈C.trueTransitionDomain i j:=
    pr ((C.true_transition_domain_open i j).mem_nhds (show (actualAxisRepack z).2∈C.trueTransitionDomain i j by rw [wr];exact yij))
  have same:V=ᶠ[𝓝 z] (X∘F'):=by
    filter_upwards [nearby] with w W
    let u:=(C.chart i).symm (actualAxisRepack w).2
    have U:u∈(C.chart j).source:=W.2
    have join:f (actualAxisRepack w).2=e u.val.2.val:=(native u U).2
    change (N.product ((actualAxisRepack w).1,u.val.2.val)).val=
      (N.product ((actualAxisRepack (F' w)).1,e.symm (actualAxisRepack (F' w)).2)).val
    change _=(N.product ((actualAxisRepack (actualAxisRepack.symm ((actualAxisRepack w).1,f (actualAxisRepack w).2))).1,
      e.symm ((actualAxisRepack (actualAxisRepack.symm ((actualAxisRepack w).1,f (actualAxisRepack w).2))).2))).val
    rw [ContinuousLinearEquiv.apply_symm_apply,join,e.left_inv (native u U).1]
  exact (xd.comp z dF.mdifferentiableAt).congr_of_eventuallyEq same

/-- Composing the original *installed* metric with its real scaled writer
pays the four-dimensional tensor on an entire open positive germ.  Only
the event germ and the differential of the coordinate change are needed;
neither a metric price nor its derivative or another inverse is an input. -/
theorem the_actual_raw_side_of_the_installed_switch_is_the_literal_four_tensor_on_the_same_terminal_writer_after_its_genuine_spacetime_change_on_the_entire_positive_germ
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) J F)(L:(ℝ×F)≃L[ℝ]SpaceModel)
    (native:letI:=H.actualOrbitChartedSpace;∀p u,u∈(A.core p).source→u.val∈(extChartAt CutModel p).source ∧ L (A.core p u)=(extChartAt CutModel p) u.val)
    (i:C30RTod5SignedFillIndex H J)(p:C30RBase H)(b:Bool)(s:ℝ)(h:E→E)(X:E→M)(z:E):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let V:=c30rTod5TrueOriginalSpacetimeWriterOfSignedRoom N C i
    let raw:=fun w:E=>c30rTod5RawFromOneActualOriginalHome N Q C i b p s (actualAxisRepack w).2
    (actualAxisRepack (h z)).2∈C.trueTransitionDomain i (.inl (b,p))→
    DifferentiableAt ℝ h z→(∀ᶠ u in 𝓝 z,DifferentiableAt ℝ h u)→
    X=ᶠ[𝓝 z] (V∘h)→
    actualCoordinatePull h raw=ᶠ[𝓝 z] restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s) :=by
  intro C V raw hz dh near event
  have pr:ContinuousAt (fun w:E=>(actualAxisRepack (h w)).2) z:=
     (continuous_snd.comp actualAxisRepack.continuous).continuousAt.comp dh.continuousAt
  have hit:∀ᶠ u in 𝓝 z,(actualAxisRepack (h u)).2∈C.trueTransitionDomain i (.inl (b,p)):=
     pr ((C.true_transition_domain_open i (.inl (b,p))).mem_nhds hz)
  have rawE:=the_raw_canonical_input_of_the_actual_physical_filling_is_its_own_spacetime_pullback_on_the_whole_open_overlap_at_every_time_and_every_parameter N Q A L native i p b s (h z) hz
  have rawAt:∀ᶠ w in 𝓝 z, raw (h w)=restMassActualNativeSpacetimeTensorPull V (c30rGlobalSharpTensor Q s) (h w):=
     rawE.comp_tendsto dh.continuousAt.tendsto
  filter_upwards [near,hit,rawAt,event.eventuallyEq_nhds] with u du hu ru eu
  let y:=(actualAxisRepack (h u)).2
  let x:=(C.chart i).symm y
  have s₁:x∈(C.chart i).source:=(C.chart i).map_target hu.1
  have s₂:x∈(C.chart (.inl (b,p))).source:=hu.2
  have yr:(actualAxisRepack (h u)).2=C.chart i x:=((C.chart i).right_inv hu.1).symm
  have dv:=actualSignedRawWriterDifferentiable N A L native i b p x (h u) s₁ s₂ yr
  have wr:=the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut
     V X (c30rGlobalSharpTensor Q s) h u du dv eu
  rw [wr]
  change (actualChartJacobian h u).transpose*raw (h u)*actualChartJacobian h u=_
  rw [ru]
  rfl
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_raw_side_of_the_installed_switch_is_the_literal_four_tensor_on_the_same_terminal_writer_after_its_genuine_spacetime_change_on_the_entire_positive_germ
