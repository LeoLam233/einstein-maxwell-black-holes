import C30RSeatEndsTheSameTrueCorotatingDilatedEventReadsBothOriginalPhysicalFourTensorsByExactlyTheComposedNativeJacobianInsideEveryRealPositiveReceivingRoomR3
import C30RTod5TheRawOriginalPartOfEachActualSignedSwitchIsExactlyThePhysicalTensorPulledBackByThatSameClockAndChartR3
import C30RTod5TheRawOriginalMetricOfEveryActualSignedRoomIsTheLiteralStationaryPullbackByItsOwnTrueOriginalOrbitReaderR2
import C30RSeatEndsTheSameCanonicalErnstMetricAndBothOfItsStationaryCovectorSlotsArePreservedByEveryOriginalFlowTimeOnTheActualExteriorBeforeAnyEndOrClockIsChosen

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S J F:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][NormedAddCommGroup F][NormedSpace ℝ F]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}{K:Set (C30RBase H)}{d:K→ℝ}

private theorem timeRead (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (q:SpaceModel→C30RBase H)(s t:ℝ)(y:SpaceModel):
    let V:=fun w:E=>(N.product ((actualAxisRepack w).1,q (actualAxisRepack w).2)).val
    let x₀:=actualAxisRepack.symm (0,y)
    let x:=actualAxisRepack.symm (t,y)
    MDifferentiableAt STModel STModel V x₀→ restMassActualNativeSpacetimeTensorPull V (c30rGlobalSharpTensor Q s) x=
      restMassActualNativeSpacetimeTensorPull V (c30rGlobalSharpTensor Q s) x₀:=by
  intro V x₀ x reg
  let a:=actualAxisRepack.symm (t,(0:SpaceModel))
  let τ':=fun u:E=>u-a
  let W:=H.flow.eval t∘V
  have shift(w:E):actualAxisRepack (τ' w)=((actualAxisRepack w).1-t,(actualAxisRepack w).2):=by
    change actualAxisRepack (w-actualAxisRepack.symm (t,0))=_
    rw [map_sub,ContinuousLinearEquiv.apply_symm_apply];ext <;> simp
  have xread:τ' x=x₀:=by
    apply actualAxisRepack.injective
    rw [shift];simp [x,x₀]
  have event:V=W∘τ':=by
    funext u
    change (N.product ((actualAxisRepack u).1,q (actualAxisRepack u).2)).val=
      H.flow.eval t (N.product ((actualAxisRepack (τ' u)).1,q (actualAxisRepack (τ' u)).2)).val
    rw [shift,N.flow (actualAxisRepack u).1,N.flow ((actualAxisRepack u).1-t),←H.flow.add]
    congr 1 <;> ring
  have flowd:MDifferentiableAt STModel STModel (H.flow.eval t) (V x₀):=(H.metric_stationary t).1.mdifferentiable (by simp) _
  have wd:MDifferentiableAt STModel STModel W (τ' x):=xread.symm ▸ flowd.comp x₀ reg
  have ft:HasFDerivAt τ' (ContinuousLinearMap.id ℝ E) x:=(hasFDerivAt_id x).sub_const a
  have l:restMassActualNativeSpacetimeTensorPull V (c30rGlobalSharpTensor Q s) x=
      restMassActualNativeSpacetimeTensorPull W (c30rGlobalSharpTensor Q s) x₀:=by
    have real:=the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut
      W V (c30rGlobalSharpTensor Q s) τ' x ft.differentiableAt wd (Filter.Eventually.of_forall (fun u=>congrFun event u))
    have ident:actualChartJacobian τ' x=1:=by
      ext i j
      rw [actual_axis_jacobian τ' x ft.differentiableAt,ft.fderiv]
      simp [eAxis,Matrix.one_apply,eq_comm]
    change restMassActualNativeSpacetimeTensorPull V (c30rGlobalSharpTensor Q s) x=(actualChartJacobian τ' x).transpose*
      restMassActualNativeSpacetimeTensorPull W (c30rGlobalSharpTensor Q s) (τ' x)*actualChartJacobian τ' x at real
    simpa only [ident,Matrix.transpose_one,one_mul,mul_one,xread] using real
  rw [l]
  ext i j
  change c30rGlobalSharpTensor Q s (H.flow.eval t (V x₀))
     (mfderiv STModel STModel ((H.flow.eval t)∘V) x₀ (eAxis i)) (mfderiv STModel STModel ((H.flow.eval t)∘V) x₀ (eAxis j))=_
  rw [mfderiv_comp x₀ flowd reg]
  exact the_full_actual_horizontal_metric_of_the_original_physical_Ernst_triple_is_preserved_on_the_true_exterior_by_its_entire_Killing_flow_at_every_parameter
    Q s t (V x₀) (N.product _).property _ _

/-- The physical filling's raw metric in its own room, not only at time
zero or parameter one. Equality on an open spacetime germ allows the
actual raw first jet to be differentiated after the terminal reparametrization. -/
theorem the_raw_canonical_input_of_the_actual_physical_filling_is_its_own_spacetime_pullback_on_the_whole_open_overlap_at_every_time_and_every_parameter
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) J F)(L:(ℝ×F)≃L[ℝ]SpaceModel)
    (native:letI:=H.actualOrbitChartedSpace;∀p u,u∈(A.core p).source→u.val∈(extChartAt CutModel p).source ∧ L (A.core p u)=(extChartAt CutModel p) u.val)
    (i:C30RTod5SignedFillIndex H J)(p:C30RBase H)(b:Bool)(s:ℝ)(z:E):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let V:=c30rTod5TrueOriginalSpacetimeWriterOfSignedRoom N C i
    (actualAxisRepack z).2∈C.trueTransitionDomain i (.inl (b,p))→
    (fun w:E=>c30rTod5RawFromOneActualOriginalHome N Q C i b p s (actualAxisRepack w).2)=ᶠ[𝓝 z]
        restMassActualNativeSpacetimeTensorPull V (c30rGlobalSharpTensor Q s):=by
  intro C V hz
  have h:Continuous (fun w:E=>(actualAxisRepack w).2):=continuous_snd.comp actualAxisRepack.continuous
  filter_upwards [h.continuousAt.preimage_mem_nhds ((C.true_transition_domain_open i (.inl (b,p))).mem_nhds hz)] with w hw
  let y:=(actualAxisRepack w).2
  let a:=(C.chart i).symm y
  have ys:y∈(C.chart i).target:=hw.1
  have ar:a∈(C.chart i).source:=(C.chart i).map_target ys
  have br:a∈(C.chart (.inl (b,p))).source:=hw.2
  have ay:C.chart i a=y:=(C.chart i).right_inv ys
  have dV:MDifferentiableAt STModel STModel V (actualAxisRepack.symm (0,y)):=by
    rw [←ay];exact (c30rTod5_the_true_raw_positive_side_of_each_signed_room_is_the_original_metric_of_its_actual_stationary_event_writer N Q A L native i b p a ar br).1
  have yread:=c30rTod5_the_actual_raw_switch_tensor_is_the_pullback_by_its_own_written_stationary_chart N Q A L native i p b a s ar br
  change c30rTod5RawFromOneActualOriginalHome N Q C i b p s (C.chart i a)=
     restMassActualNativeSpacetimeTensorPull V (c30rGlobalSharpTensor Q s) (actualAxisRepack.symm (0,C.chart i a)) at yread
  rw [ay] at yread
  have wt:actualAxisRepack.symm ((actualAxisRepack w).1,y)=w:=actualAxisRepack.symm_apply_apply w
  have t:=timeRead N Q (c30rTod5TrueOriginalOrbitReaderOfSignedRoom C i) s (actualAxisRepack w).1 y dV
  change c30rTod5RawFromOneActualOriginalHome N Q C i b p s y=restMassActualNativeSpacetimeTensorPull V (c30rGlobalSharpTensor Q s) w
  exact yread.trans (wt ▸ t.symm)

#print axioms the_raw_canonical_input_of_the_actual_physical_filling_is_its_own_spacetime_pullback_on_the_whole_open_overlap_at_every_time_and_every_parameter
end
end EMClassification.C30RSeatEnds