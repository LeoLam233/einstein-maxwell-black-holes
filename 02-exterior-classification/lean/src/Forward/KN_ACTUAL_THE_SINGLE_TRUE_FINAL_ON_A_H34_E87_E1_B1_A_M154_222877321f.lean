import TOD2_FORWARD_KN_ACTUAL_EACH_ACTUAL_ORIGINAL_SECTION_READS_ITS_OWN_UNIT_NORMAL_POSITIVE_KILLING_LAPSE_AND_ZERO_IMMERSION_MEAN_IN_THE_SAME_HODGE_HE2200B7E08_M138
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRicci StationaryRotation StationaryTransform ChartCovariance KNConverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def knActualOriginalCanonicalMassOfTheTrueHorizontalSection
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (q:OrbitSpace H.flow H.outside):ℝ:=
  let p:=(σ q).val
  let T:=D.a⁻¹ • H.T p
  (1+H.g p T T)/(2*Complex.normSq (chiAngle ((1-knActualRawPhysicalMarkedErnst H D p)/2) (Real.pi/2)))

theorem kn_actual_the_scalar_lapse_and_mass_of_the_same_true_normalized_section_are_the_native_lapse_and_mass_on_an_entire_original_Ernst_room_germ_before_differentiation
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (ν:(q:OrbitSpace H.flow H.outside)→TVec (σ q).val) (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let T:=fun x=>D.a⁻¹ • H.T x
    let L:=fun q=> -met (κ q) (ν q) (T (κ q))
    let μ:=knActualOriginalCanonicalMassOfTheTrueHorizontalSection H D σ
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun z:E=>(restMassActualProductChartRead W e D.a⁻¹ z).val
    let k:=κ∘e.symm
    let Er:=knActualRawPhysicalMarkedErnst H D∘s
    let U:=originalU Er
    let t:=Real.pi/2
    let H':=knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (∀q,met (κ q) (ν q) (ν q)= -1) →
    (∀q,∀u:TangentSpace CutModel q,met (κ q) (ν q) (mfderiv CutModel STModel κ q u)=0) →
    (∀q,0<L q ∧ L q≤μ q) →
    ∀(d:H'.outside)(P:ActualAffinePhysicalBox H' d),(∀z,(P.read z).val=s z) →
    ∀(Φ:E→ℂ)(F K:E→Two),ActualOriginalRotationChart P.dom P.metric Er Φ F K →
    (∀z∈P.dom,0<1+P.metric z 0 0) →
    let G:=registeredAngleMetric P.metric U (fun _=>actualRecoveryNativeGaugeFromOldMetric P.metric (registeredAngleD U t)) t
    let ι:=restTimeWrittenSlice 0
    let h:=fun v=>restMassPhysicalSpatialBlock G (ι v)
    let N:=restMassTrueGraphLapse G∘ι
    let m:=fun v=>(1+P.metric (ι v) 0 0)/(2*registeredAngleD U t (ι v))
    (∀v,ι v∈P.dom→∀u:Tangent,u≠0→0<spinPhysicalQuadratic (h v) u) →
    ∀v∈e.target,ι v∈P.dom →
      let p:=k v
      let χ:=extChartAt STModel p
      let n:=fun a:SpaceModel=>chartForward p (k a) (ν (e.symm a))
      let j:=χ∘k
      let A:=actualGraphImmersionMaximalGauge (coordTensor met p) j n v
      N=ᶠ[𝓝 v](L∘e.symm) ∧ m=ᶠ[𝓝 v](μ∘e.symm) ∧
        0<N v ∧ N v≤m v ∧ (A=0→Matrix.trace ((h v)⁻¹*knActualNativeOriginalSliceCoordinateShape G (ι v))=0):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro κ met T L μ W s k Er U t H' ss ec ei unit ortho contact d P reads Φ F K src safe G ι h N m space v ev hv p χ n j A
  let normalRead:OrbitSpace H.flow H.outside→E:=fun q=>ν q
  let normalOnDOC:H.actualOutsideOpen→E:=fun x=>normalRead (H.actualOrbitProjection x)
  let η:(x:M)→TVec x:=actualRecoveryExtendDOC H (0:E) normalOnDOC
  have en(q:OrbitSpace H.flow H.outside):η (κ q)=ν q:=
    (actual_recovery_extended_DOC_read_on_its_physical_source H (0:E) normalOnDOC (σ q)).trans
      (congrArg normalRead (sec q))
  let L':=fun q=> -met (κ q) (η (κ q)) (T (κ q))
  have ll:L'=L:=funext (fun q=>congrArg (fun v:TVec (κ q)=> -met (κ q) v (T (κ q))) (en q))
  have uq(q:OrbitSpace H.flow H.outside):met (κ q) (η (κ q)) (η (κ q))= -1:=by rw [en];exact unit q
  have oq(q:OrbitSpace H.flow H.outside)(u:TangentSpace CutModel q):met (κ q) (η (κ q)) (mfderiv CutModel STModel κ q u)=0:=by rw [en];exact ortho q u
  have lp(q:OrbitSpace H.flow H.outside):0<L' q:=by rw [ll];exact (contact q).1
  have law:=( kn_actual_one_given_raw_positive_Ernst_room_on_the_real_section_reads_its_actual_normal_Killing_lapse_and_mean_curvature_in_the_same_marked_chart H D σ sec η e ss ec ei uq oq lp d P reads Φ F K src safe)
  let A₀:=e.target∩ι ⁻¹' P.dom
  have ic:Continuous ι:=continuous_iff_continuousAt.mpr fun a=>(rest_time_written_slice_hasFDerivAt 0 a).continuousAt
  have oa:IsOpen A₀:=e.open_target.inter (src.ernst.isOpen.preimage ic)
  have va:v∈A₀:=⟨ev,hv⟩
  have native:=( kn_actual_every_supplied_genuine_ADM_actual_section_room_with_the_actual_read_map_itself_owns_the_full_horizontal_metric_and_stationary_time_column_on_its_native_chart H D σ e ss ec ei d P reads safe)
  have hq:=(rest_mass_actual_original_graph_global_product_smooth_both_ways D.product (fun q=>(D.product.symm (σ q)).1) (contMDiff_fst.comp (D.productInverseSmooth.comp ss)) D.productSmooth D.productInverseSmooth).1
  have yn(a:SpaceModel)(ha:a∈A₀):N a=L (e.symm a):=by
    have ea:=(law a ha.1 ha.2 (space a ha.2)).1
    exact ea.trans (congrFun ll (e.symm a))
  have ym(a:SpaceModel)(ha:a∈A₀):m a=μ (e.symm a):=by
    let z:=ι a
    have hz:restActualGraphProjection z∈e.target:=(rest_actual_graph_projection_slice 0 a).symm ▸ ha.1
    have sd:MDifferentiableAt NativeSpaceTimeModel STModel s z:=
      ((contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).contMDiffAt.comp z (((rest_mass_actual_product_chart_read_smooth W e D.a⁻¹ hq ei) z hz).contMDiffAt ((e.open_target.preimage restActualGraphProjection.continuous).mem_nhds hz))).mdifferentiableAt (by simp)
    have yk:s z=k a:=(kn_actual_on_the_original_zero_section_all_three_spatial_product_columns_are_the_derivatives_of_the_same_given_section_itself H D σ sec e a sd).1
    obtain ⟨clk,_,old⟩:=native z ⟨ha.2,hz⟩
    have old00:P.metric z 0 0=H.g (s z) (T (s z)) (T (s z)):=by
      have ecv:=congrArg (fun B:FourMatrix=>B 0 0) (old H.g)
      change P.metric z 0 0=H.g (s z) _ _ at ecv
      rwa [clk] at ecv
    change (1+P.metric z 0 0)/(2*Complex.normSq (chiAngle ((1-knActualRawPhysicalMarkedErnst H D (s z))/2) (Real.pi/2)))=_
    rw [old00,yk]
    rfl
  have ln:N=ᶠ[𝓝 v](L∘e.symm):=(oa.eventually_mem va).mono (fun a ha=>yn a ha)
  have lm:m=ᶠ[𝓝 v](μ∘e.symm):=(oa.eventually_mem va).mono (fun a ha=>ym a ha)
  refine ⟨ln,lm,(yn v va).symm ▸ (contact _).1,?_,?_⟩
  · rw [yn v va,ym v va];exact (contact _).2
  · intro mx
    obtain ⟨_,law'⟩:=law v ev hv (space v hv)
    have nn:(fun a:SpaceModel=>chartForward p (k a) (η (k a)))=n:=funext fun a=>congrArg (chartForward p (k a)) (en (e.symm a))
    have mr:L' (e.symm v)≤m v:=by rw [ll,ym v va];exact (contact _).2
    exact (law' (m v) mr (nn.symm ▸ mx)).2.2
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_scalar_lapse_and_mass_of_the_same_true_normalized_section_are_the_native_lapse_and_mass_on_an_entire_original_Ernst_room_germ_before_differentiation
