import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_GLOBAL_SECTION_NORMAL_ITS_PHYSICAL_KILLING_LAPSE_AND_THE_DIV_ZERO_MAXIMAL_IMMERSION_RETURN_THE_NATIVE_GAUSS_LA_HBFF28BC529_M116
import TOD2_FORWARD_KN_ACTUAL_EVERY_GENUINE_POSITIVE_ADM_SECTION_BOX_OWNS_ITS_FULL_PHYSICAL_HORIZONTAL_METRIC_AND_REAL_STATIONARY_COLUMN_THROUGHOUT_ITS_NATIVE_CHART_WITHOUT_RESELECTING_THE_ERNST_ROOM_M111
import integration_tod3.RecoveryActualTheOriginalOldChartAndQZeroPositiveBuildTheMetricConnectionOfItsPrescribedNativeGauge
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_STATIONARY_ERNST_CHART_AND_THE_SPACELIKENESS_OF_ITS_TRUE_HORIZONTAL_SECTION_ALONE_PRODUCE_THE_FULL_NATIVE__H230B36AD08_M110
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRicci StationaryRotation StationaryTransform ChartCovariance KNConverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 22000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_one_given_raw_positive_Ernst_room_on_the_real_section_reads_its_actual_normal_Killing_lapse_and_mean_curvature_in_the_same_marked_chart
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (η:(u:M)→TVec u) (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let T:=fun x=>D.a⁻¹ • H.T x
    let L:=fun q=> -met (κ q) (η (κ q)) (T (κ q))
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun z:E=>(restMassActualProductChartRead W e D.a⁻¹ z).val
    let k:=κ∘e.symm
    let Er:=knActualRawPhysicalMarkedErnst H D∘s
    let U:=originalU Er
    let t:=Real.pi/2
    let H':=knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (∀q,met (κ q) (η (κ q)) (η (κ q))= -1) →
    (∀q,∀u:TangentSpace CutModel q,met (κ q) (η (κ q)) (mfderiv CutModel STModel κ q u)=0) →
    (∀q,0<L q) →
    ∀(d:H'.outside)(P:ActualAffinePhysicalBox H' d),(∀z,(P.read z).val=s z) →
    ∀(Φ:E→ℂ)(F K:E→Two),ActualOriginalRotationChart P.dom P.metric Er Φ F K →
    (∀z∈P.dom,0<1+P.metric z 0 0) →
    let G:=registeredAngleMetric P.metric U (fun _=>actualRecoveryNativeGaugeFromOldMetric P.metric (registeredAngleD U t)) t
    let ι:=restTimeWrittenSlice 0
    ∀v∈e.target,ι v∈P.dom →
      let y:=ι v
      let p:=k v
      let χ:=extChartAt STModel p
      let h:=restMassPhysicalSpatialBlock G y
      let N:=restMassTrueGraphLapse G y
      let n:=fun a:SpaceModel=>chartForward p (k a) (η (k a))
      let j:=χ∘k
      let A:=actualGraphImmersionMaximalGauge (coordTensor met p) j n v
      (∀u:Tangent,u≠0→0<spinPhysicalQuadratic h u) →
        N=L (e.symm v) ∧ ∀m:ℝ,L (e.symm v)≤m→ A=0 →
          0<N ∧ N≤m ∧ Matrix.trace (h⁻¹*knActualNativeOriginalSliceCoordinateShape G y)=0:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro κ met T L W s k Er U t H' ss ec ei unit orth lp d P reads Φ F K src safe G ι v ev hv y p χ h N n j A space
  let O:=P.dom∩restActualGraphProjection ⁻¹' e.target
  have op:IsOpen O:=src.ernst.isOpen.inter (e.open_target.preimage restActualGraphProjection.continuous)
  have inO:y∈O:=by
    refine ⟨hv,?_⟩
    change restActualGraphProjection (restTimeWrittenSlice 0 v)∈e.target
    rw [rest_actual_graph_projection_slice]
    exact ev
  have native:=( kn_actual_every_supplied_genuine_ADM_actual_section_room_with_the_actual_read_map_itself_owns_the_full_horizontal_metric_and_stationary_time_column_on_its_native_chart H D σ e ss ec ei d P reads safe)
  have rt:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart P.dom P.metric Er Φ F K src safe
  have sy(z:E):(G z).transpose=G z:=actual_registered_metric_symmetry P.metric U _ src.gSymm t z
  have reg:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G y (rt.2.2 y hv) (rt.2.1 y hv) (sy y) space).1
  have sb(x:M)(u w:TVec x):met x u w=met x w u:=by
    change _ * (H.g x _ _) = _ * (H.g x _ _)
    exact congrArg (fun a:ℝ=>_ * a) (actualMetric_symmetry H.g H.lorentz x _ _)
  let Ht:=fun q:OrbitSpace H.flow H.outside=>(D.product.symm (σ q)).1
  have hts:ContMDiff CutModel RModel ∞ Ht:=contMDiff_fst.comp (D.productInverseSmooth.comp ss)
  obtain ⟨ws,wi⟩:=rest_mass_actual_original_graph_global_product_smooth_both_ways D.product Ht hts D.productSmooth D.productInverseSmooth
  have w0(q:OrbitSpace H.flow H.outside):(W (D.a⁻¹*0,q)).val=κ q:=by
    have ob:=D.orbit (D.product.symm (σ q)).1 (D.product.symm (σ q)).2
    rw [Prod.mk.eta,D.product.apply_symm_apply,sec] at ob
    change (D.product (D.a⁻¹*0+(D.product.symm (σ q)).1,q)).val=(σ q).val
    rw [mul_zero,zero_add]
    exact (congrArg (fun r=>(D.product ((D.product.symm (σ q)).1,r)).val) ob).trans (congrArg Subtype.val (D.product.apply_symm_apply (σ q)))
  let k₀:SpaceModel→M:=(fun u=>(W (D.a⁻¹*0,u)).val)∘e.symm
  have kw:k₀=k:=funext fun u=>w0 (e.symm u)
  have sp:s y=p:=by
    change (W (D.a⁻¹*((restTimeWrittenSlice 0 v) 0),e.symm (restActualGraphProjection (restTimeWrittenSlice 0 v)))).val=κ (e.symm v)
    rw [(rest_time_written_slice_reads 0 v (0:Ix3)).1,rest_actual_graph_projection_slice]
    exact w0 (e.symm v)
  have sd:ContMDiff CutModel STModel ∞ κ:=contMDiff_subtype_val.comp ss
  have ie:ContMDiffAt NativeSpaceModel CutModel ∞ e.symm v:=(ei v ev).contMDiffAt (e.open_target.mem_nhds ev)
  have oo(u:SpaceModel):met (k v) (η (k v)) (mfderiv NativeSpaceModel STModel k v u)=0:=by
    let Wₛ:=mfderiv NativeSpaceModel CutModel e.symm v
    have chain:=mfderiv_comp (I:=NativeSpaceModel) (I':=CutModel) (I'':=STModel) v (sd.contMDiffAt.mdifferentiableAt (by simp)) (ie.mdifferentiableAt (by simp))
    have col:mfderiv NativeSpaceModel STModel k v u=mfderiv CutModel STModel κ (e.symm v) (Wₛ u):=congrArg (fun J:SpaceModel→L[ℝ]TVec (k v)=>J u) chain
    exact (congrArg (fun a:TVec (k v)=>met (k v) (η (k v)) a) col).trans (orth (e.symm v) (Wₛ u))
  let b₀:ℝ:= -met (s y) (η (s y)) (mfderiv NativeSpaceTimeModel STModel s y (eAxis 0))
  have lb:b₀=L (e.symm v):=by
    change -met (s y) (η (s y)) (mfderiv NativeSpaceTimeModel STModel s y (eAxis 0))= -met p (η p) (T p)
    have col:mfderiv NativeSpaceTimeModel STModel s y (eAxis 0)=T (s y):=(native y inO).1
    rw [col,sp]
  let a₀:=actualGraphImmersionMaximalGauge (coordTensor met (s y)) (extChartAt STModel (s y)∘k₀) (fun a=>chartForward (s y) (k₀ a) (η (k₀ a))) v
  have mean:a₀=A:=by
    change actualGraphImmersionMaximalGauge (coordTensor met (s y)) (extChartAt STModel (s y)∘k₀) (fun a=>chartForward (s y) (k₀ a) (η (k₀ a))) v=
      actualGraphImmersionMaximalGauge (coordTensor met p) (extChartAt STModel p∘k) (fun a=>chartForward p (k a) (η (k a))) v
    rw [kw,sp]
  have unit₀:met (k₀ v) (η (k₀ v)) (η (k₀ v))= -1:=by
    rw [kw];exact unit (e.symm v)
  have ortho₀:∀u:SpaceModel,met (k₀ v) (η (k₀ v)) (mfderiv NativeSpaceModel STModel k₀ v u)=0:=by
    rw [kw];exact oo
  have eqG:EqOn (restMassActualNativeSpacetimeTensorPull s met) G O:=fun z hz=>(native z hz).2.1
  have pos₀:0<b₀:=lb.symm ▸ lp (e.symm v)
  have gis(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>G z i j) O:=(rt.1 i j).mono (fun _ hz=>hz.1)
  have neg:∀z∈O,(G z).det<0:=fun z hz=>rt.2.1 z hz.1
  have price:N=b₀ ∧ ∀m:ℝ,b₀≤m→a₀=0→0<N ∧ N≤m ∧ Matrix.trace (h⁻¹*knActualNativeOriginalSliceCoordinateShape G y)=0:=
    kn_actual_the_same_true_stationary_horizontal_section_transports_its_actual_future_normal_lapse_and_zero_immersion_mean_curvature_into_any_real_Killing_Gauss_product_without_an_additional_chart_normal_or_scalar_read
      H W e D.a⁻¹ (inv_ne_zero D.a0.ne') ws wi ec ei met sb O op G gis sy neg 0 v ev inO η eqG reg unit₀ ortho₀ pos₀
  refine ⟨price.1.trans lb,?_⟩
  intro m contact maximal
  exact price.2 m (lb.symm ▸ contact) (mean.trans maximal)
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_given_raw_positive_Ernst_room_on_the_real_section_reads_its_actual_normal_Killing_lapse_and_mean_curvature_in_the_same_marked_chart
