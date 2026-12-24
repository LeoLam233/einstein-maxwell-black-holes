import C30RSeatSpin.OriginalPhysicalTheSameWholeRegularPositiveChartReadsItsExactOldGraphEventAndRealCentralZoomInTheActualSignedGaussEnvironmentR2

/-! One actual finite physical room pays both native directions of
the same original positive chart and the full even Gauss room. The
unit conormal is produced from the very same signed pressure and
the positive physical chart rank is read from its true zero tensor. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix TopologicalSpace
open Tod4 SpinEnd SpinClifford Recovery StationaryRicci StationaryTransform RestHarmonic ChartCovariance
open EMClassification.C30RSeatEnds
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Sg" => actualGraphFaceMetricSign
variable {M S X:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace X]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

theorem c30rTod2_the_same_actual_finite_shape_signed_pressure_and_original_positive_events_supply_its_true_native_even_Gauss_room
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:D.a=1)(ea:D.electric=Qe.a)(eb:D.magnetic=Qe.b)(et:D.twist=Qe.ψ)
    (w:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1)
    (U:Set X)(Uo:IsOpen U)[Nonempty U](π:U≃ₜQ)
    (e:OpenPartialHomeomorph X V)(ρ:X≃ₜX)
    (keep:∀x∈e.source,ρ x∈e.source)
    (coord:∀x∈e.source,e (ρ x)=actualGraphFaceReflect (e x))
    (h:V→ℝ)(F:E→M)(O:Set E)(B:E→ChartBilinear)(A:Cov2)(T:E→E):
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    let σ:Q→H.actualOutsideOpen:=fun q=>D.product (w q,q)
    let κ:Q→M:=fun q=>(σ q).val
    let k:=actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo π e
    let J:=actualStationaryGraphWrittenInclusion h
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    (∀q,H.actualOrbitProjection (σ q)=q) →
    ContMDiff CutModel STModel ∞ σ →
    ContMDiff CutModel STModel ∞ κ →
    ContDiffOn ℝ ∞ h e.target →
    ContDiffOn ℝ ∞ B O → ContDiffOn ℝ ∞ T O →
    (∀i j,ContDiffOn ℝ ∞ (fun z=>A z i j) O) →
    (∀z∈O,T (actualFaceReflectLinear z)=actualFaceReflectLinear (T z)) →
    (∀z∈O,∀u v,B (actualFaceReflectLinear z) (actualFaceReflectLinear u) (actualFaceReflectLinear v)=B z u v) →
    actualGraphFaceMetricPull A=A →
    (∀z∈O,B z (eAxis 0) (eAxis 0)<0 ∧ chartB A z (eAxis 0) (eAxis 0)<0 ∧
      (1/2:ℝ)<1+B z (T z) (T z)) →
    MapsTo J e.target O →
    (∀y∈e.target,(A (J y)).transpose=A (J y) ∧ IsUnit (A (J y)).det ∧
      ∃L:E≃L[ℝ]E,∀u v,chartB A (J y) u v=graphMinkowskiPair (L u) (L v)) →
    (∀y∈e.target,0<actualGraphNativeFullJetPressure A (actualGraphFullJetDisplay h y)) →
    (∀y∈e.target,h (actualGraphFaceReflect y)= -h y) →
    (∀y∈k.target,κ (k.symm y)=F (J y) ∧ ContMDiffAt STModel STModel ∞ F (J y) ∧
      mfderiv STModel STModel F (J y) (T (J y))=H.T (F (J y)) ∧ ∀a b,
      B (J y) a b=H.g (F (J y)) (mfderiv STModel STModel F (J y) a) (mfderiv STModel STModel F (J y) b) ∧
      chartB A (J y) a b=c30rGlobalSharpTensor Qe 0 (F (J y))
        (mfderiv STModel STModel F (J y) a) (mfderiv STModel STModel F (J y) b)) →
    ∃W:ActualSpinMetricDoubleRoom X,
      W.chart=e ∧
      ContMDiffOn CutModel NativeSpaceModel ∞
        (actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo π W.chart)
        (actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo π W.chart).source ∧
      ContMDiffOn NativeSpaceModel CutModel ∞
        (actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo π W.chart).symm
        (actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo π W.chart).target ∧
      (∀y∈k.target,W.gram y=restMassActualNativeSpatialSectionPull (κ∘k.symm) met y) ∧
      (∀y∈W.chart.target,∀i j,W.gram y i j=W.gram y j i) ∧
      (∀y∈W.chart.target,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (W.gram y) v) ∧
      (∀x∈W.chart.source,W.compatibleAt (W.copy ρ) x ∧
        (actualSpatialTransferMatrix (fderiv ℝ (W.chart∘ρ∘W.chart.symm) (W.chart x))).det= -1):=by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro σ κ k J met sec σs κs hs Bs Ts As Tturn Bturn Aturn time into lor press odd read
  have subset:k.target⊆e.target:=fun _ hy=>hy.1
  let n:=fun y=>stationaryGraphNormalCoord A (actualGraphVerticalPhysicalSlope h) (J y)
  have rank(y:V)(hy:y∈k.target):PhysicalRegularAt F (J y):=
    c30rTod2_the_true_positive_canonical_metric_slots_give_the_full_rank_of_its_original_writer_in_the_signed_Gauss_environment
      Qe F A (J y) (read y hy).2.1 (lor y (subset hy)).2.1
      (fun u v=>((read y hy).2.2.2 u v).2)
  obtain ⟨kf,kb⟩:=c30rTod2_the_actual_regular_finite_graph_chart_has_both_native_smooth_directions_from_its_own_full_rank_positive_spacetime_events
    D w k F h (hs.mono subset) κs rank (fun y hy=>(read y hy).1.symm)
  have turnK:actualFaceReflectLinear (eAxis 0)= -eAxis 0:=by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [actualFaceReflectLinear_slot,eAxis,
      show Sg 0=(-1:ℝ) by rfl,show Sg 1=(-1:ℝ) by rfl,
      show Sg 2=(1:ℝ) by rfl,show Sg 3=(1:ℝ) by rfl]
  have normals(y:V)(hy:y∈e.target):chartB A (J y) (n y) (n y)= -1 ∧
      ∀v,chartB A (J y) (n y) (fderiv ℝ J y v)=0:=by
    have hd:DifferentiableAt ℝ h y:=((hs y hy).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
    exact c30rTod2_the_actual_positive_pressure_of_the_same_signed_roof_pays_its_true_unit_sharp_normal_and_three_tangent_orthogonalities
      A h y hd (lor y hy).1 (lor y hy).2.1 (press y hy)
  exact the_true_finite_signed_limit_roof_and_same_original_stationary_writer_produce_one_actual_positive_Gauss_reflection_room
    H D Qe unit ea eb et σ sec U Uo π e ρ keep coord F h hs O B A T (eAxis 0) Bs Ts As turnK Tturn Bturn Aturn
    (fun z hz=>⟨(time z hz).1,(time z hz).2.1⟩)
    (fun z hz=>(by norm_num : (0:ℝ)<1/2).trans ((time z hz).2.2)) gap n
    σs kf kb into (fun y hy=>(read y hy).2.1) (fun y hy=>(read y hy).1)
    (fun y hy a b=>((read y hy).2.2.2 a b).1)
    (fun y hy a b=>((read y hy).2.2.2 a b).2)
    (fun y hy=>(read y hy).2.2.1) odd (fun y hy=>(lor y hy).2.2) normals

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_same_actual_finite_shape_signed_pressure_and_original_positive_events_supply_its_true_native_even_Gauss_room
