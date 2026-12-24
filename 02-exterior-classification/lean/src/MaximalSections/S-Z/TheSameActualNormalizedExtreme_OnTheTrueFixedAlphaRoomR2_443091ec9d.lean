import C30RTod5TheActualFixedAlphaRoomReadsItsOwnNativePhysicalBaseLapseUsingOnlyTheSameTrueTimeAndOrbitProjection
import C30RTod5TheTwoActualReadingsOfOneFixedAlphaGraphEventGiveItsExactOriginalNativeMaximalGraphGerm

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace C30RSeatEnds
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S D:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace D][T2Space D][ChartedSpace V D][IsManifold CutModel ∞ D]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

set_option maxHeartbeats 0 in
/-- On its unchanged fixed-alpha room, the genuine compact normalized zero
already has its full geometric maximal law and its native comparison lapse.
The original product is used both to recognize the actual graph and to
transport its uniquely normalized observer. -/
theorem c30rTod5_the_same_actual_true_normalized_sharp_zero_pays_its_own_fixed_alpha_geometry_and_original_native_comparison_lapse
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A)
    (P:OpenPartialHomeomorph (C30RBase H) D)(s:ℝ)(ss:s∈Icc (0:ℝ) 1)
    (base:D)(u:D→ᵇℝ)(solved:C30RTod5ActualNormalizedSharpZero F base s u)
    (inv:∀p,ContMDiffOn 𝓘(ℝ,V) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (lor:∀p y,y∈(A.chart p).target→∃L:E≃L[ℝ]E,∀v w,
      actualFillingPair4 (F.G s p y) v w=graphMinkowskiPair (L v) (L w))
    (gap:∀x∈H.outside,c30rOriginalF H x<1)
    (X:E→M)(time:E→ℝ)(q:E→C30RBase H)(r:V→C30RBase H)
    (T:E→E)(O:Opens E)(U:Opens V)(w:V→ℝ)(x:V)(xu:x∈U)(ws:ContDiffAt ℝ ∞ w x):
    letI:=H.actualOrbitChartedSpace
    let Y:=fun z:E=>(N.product (time z,q z)).val
    let G:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)
    let K:=restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe s)
    let k:=actualGraphTiltedRepackImmersion w
    let z:=k x
    let Pw:=actualGraphVerticalPhysicalSlope w
    let n:=stationaryGraphNormalCoord K Pw∘k
    let p:=q z
    let b:=P p
    let h:=u∘(A.chart b).symm
    let price:=actualFillingCenteredNativePressure A (F.nativeSharp s) 0 b h
    let L:=c30rTod2OriginalStationaryComparisonL N Qe s (P.symm b)
    (∀p y,p∈P.source→y∈P.source→y∈(extChartAt CutModel p).source→
      let a:=extChartAt CutModel p
      P y∈(A.chart (P p)).source ∧ A.chart (P p) (P y)=a y ∧ ∀t:ℝ,
        (F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,a y))=
          c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,a y)))→
    (∀z∈O,q z∈P.source ∧ ContDiffAt ℝ ∞ time z ∧ ContMDiffAt NativeSpaceTimeModel CutModel ∞ q z ∧ X z=Y z)→
    (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O)→
    (∀z∈O,IsUnit (G z).det ∧ (G z).transpose=G z)→
    (∀z∈O,mfderiv NativeSpaceTimeModel STModel X z (T z)=H.T (X z))→
    z∈O→(∀y∈U,k y∈O→X (k y)=(N.product (u (P (r y)),r y)).val)→
    (∃L:E≃L[ℝ]E,∀v w,chartB G z v w=graphMinkowskiPair (L v) (L w))→
    G z 0 0<0→
    EqOn G K O ∧
    (∀i j,ContDiffOn ℝ ∞ (fun z=>K z i j) O) ∧
    (∀i j n z,z∈O→ iteratedFDeriv ℝ n (fun a=>K a i j) z=iteratedFDeriv ℝ n (fun a=>G a i j) z) ∧
    (∀z∈O,mfderiv NativeSpaceTimeModel STModel Y z (T z)=H.T (Y z)) ∧
    (0<stationaryGraphPressure K Pw z ∧ chartB K z (n x) (n x)= -1 ∧
      (∀v,chartB K z (n x) (fderiv ℝ k x v)=0) ∧
      actualGraphImmersionMaximalGauge K k n x=0 ∧ chartB K z (n x) (eAxis 0)<0) ∧
    0<price ∧ |L^(1/3:ℝ)/Real.sqrt price|=
     (c30rGlobalL Qe s (Y z))^(1/3:ℝ)*|chartB K z (n x) (T z)|:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro Y G K k z Pw n p b h price L reg data gs det kill zo graph lz gt
  have uc(p:D):ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target:=
    contMDiffOn_iff_contDiffOn.mp (solved.1.comp_contMDiffOn (inv p))
  have native(q:D)(y:V)(qy:y∈(A.chart q).target):
    ∃L:E≃L[ℝ]E,∀v w,chartB ((F.nativeSharp s).metricAt 0 q) (actualAxisRepack.symm (0,y)) v w=graphMinkowskiPair (L v) (L w):=by
    obtain ⟨L,m⟩:=lor q y qy
    refine ⟨L,fun v w=>?_⟩
    have read:((F.nativeSharp s).metricAt 0 q) (actualAxisRepack.symm (0,y))=F.G s q y:=
      F.nativeSharpReadsAllOriginalMetricSlots s 0 q y
    have rd:chartB ((F.nativeSharp s).metricAt 0 q) (actualAxisRepack.symm (0,y)) v w=actualFillingPair4 (F.G s q y) w v:=by
      rw [chartB_eval,read]
      unfold actualFillingPair4
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
    have switch:graphMinkowskiPair (L w) (L v)=graphMinkowskiPair (L v) (L w):=by
      unfold graphMinkowskiPair
      rw [mul_comm ((L w) 0) ((L v) 0)]
      congr 1
      exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)
    exact rd.trans ((m w v).trans switch)
  have germ:=c30rTod5_the_same_true_fixed_alpha_graph_event_identifies_both_its_native_height_and_its_original_orbit_on_the_whole_physical_germ
    N P X time q r u w U O x xu ws zo (fun z hz=>(data z hz).2.2.2) graph
  have root:∀ᶠ y in 𝓝 x,time (k y)=u (P (q (k y))):=germ.mono (fun y hy=>hy.1)
  obtain ⟨eq,ks,jet,kt,pr,un,orth,max,future⟩:=
    c30rTod5_the_same_retained_native_compact_zero_pays_its_regular_fixed_alpha_geometric_law_in_the_literal_original_product_receiving_room
      N Qe A F P s u uc solved.2.2.1 solved.2.2.2 native X O time q T w x ws reg data gs det kill zo root lz gt
  have eqGK:EqOn G K O:=eq
  have Lz:∃L:E≃L[ℝ]E,∀v w,chartB K z v w=graphMinkowskiPair (L v) (L w):=by
    obtain ⟨A,hA⟩:=lz
    refine ⟨A,fun v w=>?_⟩
    have written:chartB K z v w=chartB G z v w:=by simp only [chartB_eval,←eqGK zo]
    exact written.trans (hA v w)
  have uz:IsUnit (K z).det ∧ (K z).transpose=K z:=by
    rw [←eqGK zo];exact det z zo
  obtain ⟨pos,norm⟩:=
    c30rTod5_the_actual_native_comparison_lapse_is_the_fixed_alpha_normal_pairing_of_its_own_regular_time_and_orbit_read
      N Qe A F P s ss u uc solved.2.2.1 gap O time q T w x ws reg
      (fun z hz=>⟨(data z hz).1,(data z hz).2.1,(data z hz).2.2.1⟩) zo root uz.2 uz.1 Lz pr (kt z zo)
  have sL:0<c30rGlobalL Qe s (Y z):=c30rTrueGlobalLPositive Qe s ss (Y z) (gap _ (N.product (time z,q z)).property)
  have RHS:0≤(c30rGlobalL Qe s (Y z))^(1/3:ℝ)*|chartB K z (n x) (T z)|:=
    mul_nonneg (Real.rpow_nonneg sL.le _) (abs_nonneg _)
  exact ⟨eq,ks,jet,kt,⟨pr,un,orth,max,future⟩,pos,(congrArg abs norm).trans (abs_of_nonneg RHS)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_true_normalized_sharp_zero_pays_its_own_fixed_alpha_geometry_and_original_native_comparison_lapse
