import C30RTod5EveryLateInstalledCofinalCutCarriesItsExactOldGraphSolverWithNoIndependentCutOrAngularPhaseR8
import C30RTod5TheActualGeneratedAngularCapsMakeTheSameWholePhysicalFillingAndEverySelectedADMChartReflectR2
import C30RTod5TheSameActuallyNormalizedSharpZerosPayAllCofinalADMInputsWithoutChangingPhysicalShift
import integration_tod3.SpinActualSpatialVolumeAtlas

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix MeasureTheory
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S I J:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [Fintype I]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Q"=>C30RBase H
local notation "Ω"=>(ℝ×ℝ)
local notation "S₁"=>({(1:ℝ)}:Set ℝ)

set_option maxHeartbeats 0 in
/-- Actual evenness is proved for the particular solved physical
graph and the original filled tensor at one. The marked timelike
reference event of that same physical cut orients both normals. -/
theorem c30rTod5_the_solved_old_height_on_its_actual_signed_cut_equals_its_own_reflected_height
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(c:I→ℝ)(φ:I→ℝ→ℝ)
    (X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q J Ω)
    (R:C30RTod5ActualSameTruncationShellRoster A L I)
    (P:C30RTod5OriginalAngularCapSeed R S₁)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₁)
    (wm:W.model=P.producesIntrinsicCaps.writtenModel)
    (old:Bool×Q)(terminal:J)
    (q:c30rTod5SameOriginalCut e c)
    (calm:let x:=(N.product (0,q.val)).val;H.g x (H.T x) (H.T x)<0):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    let d: c30rTod5SameOriginalCut e c→ℝ:=X.radius∘Subtype.val
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
    letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
    let Z:=W.actualWholePhysicalFill old terminal
    let x₀:=actualFillingDoubleIncl d true q
    let i₀:C30RTod5SignedFillIndex H J:=.inl (true,q.val)
    (C.chart i₀) x₀=(extChartAt CutModel q.val) q.val →
    (Z.actualTensor 1 i₀ (C.chart i₀ x₀)=c30rGSharpFromOriginal N Qe q.val 1
      (actualAxisRepack.symm (0,(extChartAt CutModel q.val) q.val))) →
    ∀(A':ActualSpatialMetricAtlas D)
      (F:C30RTod5ActualSameFillingSharpFamily A')
      (j:D→C30RTod5SignedFillIndex H J)(u:D→ᵇℝ),
      (∀x,A'.chart x=C.chart (j x))→j x₀=i₀→
      (∀x y,F.G 1 x y=Z.actualTensor 1 (j x) y)→
      C30RTod5ActualNormalizedSharpZero F x₀ 1 u→
      (∀x y,y∈(A'.chart x).target→∃ E:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,actualFillingPair4 (F.G 1 x y) a b=graphMinkowskiPair (E a) (E b))→
      (∀x,u (actualFillingDoubleReflect d x)=u x) ∧
      (∀z:c30rTod5SameOriginalCut e c,u (actualFillingDoubleIncl d false z)=u (actualFillingDoubleIncl d true z)):=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  intro d D C Z x₀ i₀ co raw A' F j u charts origin metric sol Lor
  letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
  letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
  let K:=c30rTod5SameOriginalCut e c
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp X.compactCut
  letI:ConnectedSpace K:=isConnected_iff_connectedSpace.mp X.connectedCut
  letI:CompactSpace D:=actualFillingDouble_compact d A.dcont
  letI:ConnectedSpace D:=actualFillingDouble_connected d A.dcont X.nonemptyRim
  letI:T2Space D:=inferInstance
  letI:SecondCountableTopology D:=inferInstance
  letI:Nonempty D:=⟨x₀⟩
  letI:MeasurableSpace D:=borel D
  letI:BorelSpace D:=⟨rfl⟩
  letI:IsLocallyFiniteMeasure A'.volume:=A'.volume_locallyFinite
  letI:IsFiniteMeasure A'.volume:=⟨isCompact_univ.measure_lt_top⟩
  let F₀:=F.nativeSharp 1
  have maps (p:D):(A'.chart p)∈IsManifold.maximalAtlas CutModel ∞ D:=by
    rw [charts p]
    exact IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨j p,rfl⟩
  have inv(p:D):ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target:=
    contMDiffOn_symm_of_mem_maximalAtlas (maps p)
  have fwd(p:D):ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A'.chart p) (A'.chart p).source:=
    contMDiffOn_of_mem_maximalAtlas (maps p)
  have slots(p:D)(y:SpaceModel):F₀.metricAt 0 p (actualFillingNativeADMRead p y)=F.G 1 p y:=
    F.nativeSharpReadsAllOriginalMetricSlots 1 0 p y
  have same:=P.actualGeneratedPhysicalDoubleReflectsEveryNativeADMChart W wm old terminal 1 (by simp)
    A' F₀ 0 j charts (fun p y _=>(slots p y).trans (metric p y))
  have timelike:
      chartB (F₀.metricAt 0 x₀) (actualFillingNativeADMRead x₀ (A'.chart x₀ x₀)) (eAxis 0) (eAxis 0)<0:=by
    let z:=actualAxisRepack.symm ((0:ℝ),extChartAt CutModel q.val q.val)
    have v:c30rInsideSource H q.val z:=by
      change (actualAxisRepack z).2∈(extChartAt CutModel q.val).target
      simp only [z,ContinuousLinearEquiv.apply_symm_apply]
      exact (extChartAt CutModel q.val).map_source (mem_extChartAt_source q.val)
    let w:TVec (c30rSourceRoom N q.val z):=mfderiv STModel STModel (c30rSourceRoom N q.val) z (eAxis 0)
    have ev:=c30rEveryChartReadsSameSharpGlobalTensor N Qe q.val 1 z v 0 0
    change c30rGSharpFromOriginal N Qe q.val 1 z 0 0=
      c30rGlobalSharpTensor Qe 1 (c30rSourceRoom N q.val z) w w at ev
    have reads:w=H.T (c30rSourceRoom N q.val z):=c30rSourceClockIsOriginal N q.val z v
    rw [c30rSharpIdentityAtOriginalParameter,reads] at ev
    have p:c30rSourceRoom N q.val z=(N.product (0,q.val)).val:=by
      change (N.product ((actualAxisRepack z).1,(extChartAt CutModel q.val).symm (actualAxisRepack z).2)).val=_
      rw [show actualAxisRepack z=(0,extChartAt CutModel q.val q.val) from actualAxisRepack.apply_symm_apply _,
        (extChartAt CutModel q.val).left_inv (mem_extChartAt_source q.val)]
    have samex:A'.chart x₀ x₀=extChartAt CutModel q.val q.val:=by rw [charts,origin,co]
    let y:=A'.chart x₀ x₀
    let r:=actualFillingNativeADMRead x₀ y
    have Y:y∈(A'.chart x₀).target:=(A'.chart x₀).map_source (A'.memSource x₀)
    have sym:(F₀.metricAt 0 x₀ r).transpose=F₀.metricAt 0 x₀ r:=by
      change (F₀.metricAt 0 x₀ (actualFillingNativeADMRead x₀ y)).transpose=
        F₀.metricAt 0 x₀ (actualFillingNativeADMRead x₀ y)
      rw [actualFilling_native_ADM_metric_reads_same_spatial_slot]
      unfold actualFillingADMShiftMatrix actualRankMetric
      simp only [one_smul,Matrix.transpose_mul,Matrix.transpose_transpose,F₀.symmetric x₀ y Y,Matrix.mul_assoc]
    change chartB (F₀.metricAt 0 x₀) r (eAxis 0) (eAxis 0)<0
    rw [←c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator _ _ _ _ sym,
      c30rTod5_true_written_pair_on_basis_columns]
    change F₀.metricAt 0 x₀ (actualFillingNativeADMRead x₀ y) 0 0<0
    rw [slots,metric,origin]
    have yE:y=C.chart i₀ x₀:=by dsimp only [y]; rw [charts,origin]
    rw [yE,raw,ev,p]
    exact calm
  have even:=c30rTod5_the_same_two_physical_copies_and_their_true_signed_reflection_force_the_actual_finite_maximal_graph_even
    A' F₀ 0 (actualFillingDoubleReflect d) same (actualFillingDouble_reflection_is_continuous_involution d).2
    inv fwd u sol.1 sol.2.2.1 sol.2.2.2
    (fun p y Y=>by rw [slots];exact Lor p y Y) ⟨x₀,timelike⟩
  exact ⟨even,fun p=>by simpa only [actualFillingDouble_reflection_reads_same_incl,Bool.not_true] using even (actualFillingDoubleIncl d true p)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_solved_old_height_on_its_actual_signed_cut_equals_its_own_reflected_height
