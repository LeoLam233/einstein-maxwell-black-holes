import C30RTod5TheOriginalRawSharpTensorOccupiesItsOwnPositiveSideInEachPhysicalSwitchRoomR4
import C30RTod5TwoActualMixedEndWritersIdentifyTheSamePhysicalAngularGramByTheirTruePositiveReadingAndItsUniqueZeroLimitR3

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open C30RSeatEnds Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
variable {M U J F:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}
  {K:Set (C30RBase H)}{d:K→ℝ}

/-- The original point read by a material room is its own actual
quotient point, not a second stationary product. The function is
used only on the actual open side of the same doubled chart. -/
def c30rTod5TrueOriginalOrbitReaderOfSignedRoom
    (C:ActualPhysicalDoubleChartCover d (C30RTod5SignedFillIndex H J) SpaceModel)
    (i:C30RTod5SignedFillIndex H J)(z:SpaceModel):C30RBase H:=((C.chart i).symm z).val.2.val

def c30rTod5TrueOriginalSpacetimeWriterOfSignedRoom
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (C:ActualPhysicalDoubleChartCover d (C30RTod5SignedFillIndex H J) SpaceModel)
    (i:C30RTod5SignedFillIndex H J)(z:E):M:=
  (N.product ((actualAxisRepack z).1,c30rTod5TrueOriginalOrbitReaderOfSignedRoom C i (actualAxisRepack z).2)).val

/-- On either genuine original copy, including the raw side of a
switch, level one of the installed stationary tensor is the pullback
of the old physical metric by the literal spacetime event reader. -/
theorem c30rTod5_the_true_raw_positive_side_of_each_signed_room_is_the_original_metric_of_its_actual_stationary_event_writer
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) J F)
    (L:(ℝ×F)≃L[ℝ]SpaceModel)
    (read:letI:=H.actualOrbitChartedSpace; ∀ p q,q∈(A.core p).source→
      q.val∈(extChartAt CutModel p).source ∧ L (A.core p q)=(extChartAt CutModel p) q.val)
    (i:C30RTod5SignedFillIndex H J)(b:Bool)(p:C30RBase H)(x:ActualFillingDouble d):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let y:=C.chart i x
    let z:=actualAxisRepack.symm (0,y)
    let V:=c30rTod5TrueOriginalSpacetimeWriterOfSignedRoom N C i
    x∈(C.chart i).source→x∈(C.chart (.inl (b,p))).source→
    MDifferentiableAt STModel STModel V z ∧
      c30rTod5RawFromOneActualOriginalHome N Qe C i b p 1 y=
        restMassActualNativeSpacetimeTensorPull V H.g z:=by
  letI:=H.actualOrbitChartedSpace
  intro C y z V hs hp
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
  have wr:(actualAxisRepack z).2=y:=by simp only [z,ContinuousLinearEquiv.apply_symm_apply]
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
  refine ⟨(xd.comp z dF.mdifferentiableAt).congr_of_eventuallyEq same,?_⟩
  have pull:=the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut
    X V H.g F' z dF xd same
  have xeq:c30rGSharpFromOriginal N Qe p 1 (F' z)=restMassActualNativeSpacetimeTensorPull X H.g (F' z):=by
    ext a b
    rw [c30rEveryChartReadsSameSharpGlobalTensor N Qe p 1 (F' z) inside a b,c30rSharpIdentityAtOriginalParameter]
    rfl
  have eF:F' z=actualAxisRepack.symm (0,f y):=by
    change actualAxisRepack.symm ((actualAxisRepack z).1,f (actualAxisRepack z).2)=_
    simp only [z,ContinuousLinearEquiv.apply_symm_apply]
  rw [pull]
  change _=(actualChartJacobian F' z).transpose*
    restMassActualNativeSpacetimeTensorPull X H.g (F' z)*actualChartJacobian F' z
  rw [←xeq,jac,wr,eF]
  rfl

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_raw_positive_side_of_each_signed_room_is_the_original_metric_of_its_actual_stationary_event_writer
