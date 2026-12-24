import C30RTod5EveryLateInstalledCofinalCutCarriesItsExactOldGraphSolverWithNoIndependentCutOrAngularPhaseR8
import C30RTod5EachSolvedOriginalPhysicalDoubleRegistersItsSameMaximalHeightInEveryGenuineUnchangedOldChartR2
import C30RTod5TheSameOriginalCausalWindowBoundsEveryCofinalOldHeightOnlyOnItsLiteralCoreR4

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem C30RTod5ActualSameFillingSharpFamily.nativeSharp_transfers_its_true_original_pressure_to_the_signed_ADM_carrier
    {U:Type*}[TopologicalSpace U][ChartedSpace SpaceModel U]
    {A:ActualSpatialMetricAtlas U}(F:C30RTod5ActualSameFillingSharpFamily A)
    (D:ActualFillingNativeADMAtlas A)(u:U→ᵇℝ)
    (h:∀x y,D.metricAt 1 x (actualFillingNativeADMRead x y)=F.G 1 x y)
    (p:(F.nativeSharp 1).pressureAdmissible 0 u):
    D.pressureAdmissible 1 u:=by
  have same:(D.metricAt 1)=(F.nativeSharp 1).metricAt 0:=by
    funext x z
    let y:SpaceModel:=(actualAxisRepack z).2
    have id(K:ActualFillingNativeADMAtlas A)(μ:ℝ):
        K.metricAt μ x z=K.metricAt μ x (actualFillingNativeADMRead x y):=by
      unfold ActualFillingNativeADMAtlas.metricAt actualFillingNativeADMRead
      rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (id D 1).trans ((h x y).trans
      ((F.nativeSharpReadsAllOriginalMetricSlots 1 0 x y).symm.trans (id (F.nativeSharp 1) 0).symm))
  unfold ActualFillingNativeADMAtlas.pressureAdmissible at *
  rwa [same]

variable {M S I J:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [Fintype I]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Q"=>C30RBase H
local notation "Ω"=>(ℝ×ℝ)

set_option maxHeartbeats 0 in
/-- Compare the actually solved old height on the one retained
copy with the two times of its fixed original causal window.
No travel on the rounded join enters either endpoint time. -/
theorem c30rTod5_the_actual_old_graph_on_an_original_physical_cut_has_the_unchanged_original_compact_path_time_bound
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(c:I→ℝ)(φ:I→ℝ→ℝ)
    (X:C30RTod5SamePhysicalCutRadius e c φ)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q J Ω)
    (R:C30RTod5ActualSameTruncationShellRoster A L I){S₀:Set ℝ}
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₀)
    (old:Bool×Q)(terminal:J)(S:Set Q)(z:SpaceModel)
    (window:C30RTod5FixedOriginalCausalWindow H z (c30rTod5FixedOriginalZeroCore N S))
    (O:Set Q)(Oo:IsOpen O)(OK:O⊆c30rTod5SameOriginalCut e c)(SO:S⊆O)
    (keep:∀q (h:q∈O),(⟨q,OK h⟩:c30rTod5SameOriginalCut e c)∉R.baseClosed)
    (tube:∀x (h:x∈window.tube),H.actualOrbitProjection ⟨x,window.exterior h⟩∈O)
    (zD:H.selectedEnd.ι z∈H.outside)
    (zO:H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩∈O)
    (calm:let q:=H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩;let x:=(N.product (0,q)).val
      H.g x (H.T x) (H.T x)<0):
    let K:=c30rTod5SameOriginalCut e c
    let d:K→ℝ:=X.radius∘Subtype.val
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
    letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
    let Z:=W.actualWholePhysicalFill old terminal
    let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩
    let f₀:=actualFillingDoubleIncl d true ⟨q₀,OK zO⟩
    let xₐ:H.actualOutsideOpen:=⟨H.flow.eval window.a (H.selectedEnd.ι z),H.outside_stationary window.a zD⟩
    let x_b:H.actualOutsideOpen:=⟨H.flow.eval window.b (H.selectedEnd.ι z),H.outside_stationary window.b zD⟩
    ∀ (A':ActualSpatialMetricAtlas D) (D':ActualFillingNativeADMAtlas A')
      (F:C30RTod5ActualSameFillingSharpFamily A')
      (j:D→C30RTod5SignedFillIndex H J)(charts:∀x,A'.chart x=C.chart (j x))
      (u:D→ᵇℝ),
      C30RTod5ActualNormalizedSharpZero F f₀ 1 u→
      (∀x y,D'.metricAt 1 x (actualFillingNativeADMRead x y)=F.G 1 x y)→
      (∀x y,F.G 1 x y=Z.actualTensor 1 (j x) y)→
      (∀t x y,y∈(A'.chart x).target→((D'.metricAt t x (actualFillingNativeADMRead x y))⁻¹) 0 0<0)→
      (∀x y,y∈(A'.chart x).target→∀i:Ix3,((D'.metricAt 0 x (actualFillingNativeADMRead x y))⁻¹) i.succ 0=0)→
      (∀t x y,y∈(A'.chart x).target→∃ E:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,actualFillingPair4 (D'.metricAt t x (actualFillingNativeADMRead x y)) a b=graphMinkowskiPair (E a) (E b))→
      ∀q∈S,|c30rTod5PositiveFillingHeightOnOriginalBase K d u q|≤
        |(N.product.symm xₐ).1|+|(N.product.symm x_b).1|:=by
  classical
  intro K d D C Z q₀ f₀ xₐ x_b A' D' F j chars u sol at1 row time cross lor
  letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
  letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp X.compactCut
  letI:ConnectedSpace K:=isConnected_iff_connectedSpace.mp X.connectedCut
  have xc:CompactSpace D:=actualFillingDouble_compact d A.dcont
  have xn:ConnectedSpace D:=actualFillingDouble_connected d A.dcont X.nonemptyRim
  have inAtlas(p:D):(A'.chart p)∈IsManifold.maximalAtlas CutModel ∞ D:=by
    rw [chars p]
    exact IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨j p,rfl⟩
  have inv(p:D):ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target:=
    contMDiffOn_symm_of_mem_maximalAtlas (inAtlas p)
  have forw(p:D):ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A'.chart p) (A'.chart p).source:=
    contMDiffOn_of_mem_maximalAtlas (inAtlas p)
  have q:D'.pressureAdmissible 1 u:=F.nativeSharp_transfers_its_true_original_pressure_to_the_signed_ADM_carrier D' u at1 sol.2.2.1
  exact c30rTod5_the_original_compact_causal_window_bounds_the_same_old_height_independently_of_the_artificial_filling_join
    W X.continuousRadius old terminal xc xn S z window O Oo OK SO keep tube zD zO calm
    A' D' j chars inv forw lor time cross
    (fun p y _=>(at1 p y).trans (row p y)) u sol.1 sol.2.1 q

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.C30RTod5ActualSameFillingSharpFamily.nativeSharp_transfers_its_true_original_pressure_to_the_signed_ADM_carrier
#print axioms EMClassification.Tod4.c30rTod5_the_actual_old_graph_on_an_original_physical_cut_has_the_unchanged_original_compact_path_time_bound
