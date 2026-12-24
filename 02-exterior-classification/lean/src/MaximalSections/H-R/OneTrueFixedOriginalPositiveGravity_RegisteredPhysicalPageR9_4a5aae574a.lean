import C30RTod5TheRealOldLogRimChoosesItsFixedCompleteWallBeforeTheNativeAmbientWeightsAndUsesItsActualPhysicalClockOnTheWholeRoomR6
import C30RTod5TheActualRetainedAffineTimelikeColumnKeepsTheTrueFixedLogRimClockPositiveInEveryLaterFillingWithItsExactOriginalGerm
import C30RTod5TheOneOriginalFixedCompactRimAndItsLogarithmicWallTransportIntoExactlyItsOwnRetainedPageOfEachActualOldDouble
import C30RTod5TheTrueOldComparisonClockOnlyNeedsItsStrictPhysicalPressureAndFutureSignAtTheSameRetainedOrbitCenter
import C30RTod5TheFixedOriginalRimItselfPaysOneUniformTrueAmbientReserveInEveryLaterActualOldNativeSolverAtlasR2
import C30RTod5TheFixedRetainedNativeReceivingRoomHasItsExactTrueOpenTensorAndScalarIdentificationWithoutReselectingTheOldSolverCarrierR2
import C30RTod5TheSameActuallyNormalizedSharpZerosPayAllCofinalADMInputsWithoutChangingPhysicalShift

namespace EMClassification.Tod4
open Set Filter Function Topology Metric Matrix ContinuousLinearMap
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

universe uD
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- Independently of which late stationary filling is being solved,
the one genuine retained rim of a nondegenerate end reads a
uniform angle in its original physical time observer. The fixed
original height bound is the only estimate of the graph supplied
in advance. The true comparison slab and physical chart buffers,
regularity of the comparison clock, its pressure/future sign,
and its entire weighted reserve are obtained on that same rim.
The receiver law is the unchanged original chart law, not a
boundary slope premise on the moving rounded cap. -/
theorem c30rTod5_one_fixed_real_original_logarithmic_rim_pays_the_same_old_graph_angle_across_all_later_exact_registered_physical_pages
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (T:M→ℝ)(Tread:∀x:H.actualOutsideOpen,N.product.symm x=(T x.val,H.actualOrbitProjection x))
    (Ts:ContMDiffOn STModel RModel ∞ T H.outside)
    (Tf:∀x∈H.outside,∀v:TVec x,FutureCausal H.g H.timeDirection x v→
      0<actualStationaryRealTangent (mfderiv STModel RModel T x v))
    {Y:Type*}[TopologicalSpace Y][CompactSpace Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y))(m H₀:ℝ)(Hnonneg:0≤H₀)
    (deep:∀s>m,∀y:Y,(s,y)∈e.target):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let End:={q:Q|q∈e.source ∧ m<(e q).1}
    ∀(E:C30RTod5ActualDeepEndClock adm End (fun q=>(e q).1)),
    (∀x∈c30rTod5ActualPhysicalSaturation adm End,T x=E.t x)→
    (ContMDiffOn CutModel RModel ∞ (fun q:Q=>(e q).1) e.source)→
    ∃(s₀ c M:ℝ)(B:Set Q),m<s₀ ∧ 0<c ∧ 1≤M ∧ IsCompact B ∧ B⊆End ∧
    (∀y:Y,e.symm (s₀,y)∈B ∧ (s₀,y)∈e.target) ∧
    ∀{D:Type uD}[TopologicalSpace D][T2Space D][CompactSpace D][PreconnectedSpace D][Nonempty D]
      [ChartedSpace SpaceModel D][IsManifold CutModel ∞ D],
    ∀(P:OpenPartialHomeomorph Q D)(BP:B⊆P.source)
      (Ps:ContMDiffOn CutModel CutModel ∞ P.symm P.target)
      (A:ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A)
      (C:C30RTod5PhysicalFutureAffineColumn A F 1)
      (u:D→ᵇℝ)(base:D),
    C30RTod5ActualNormalizedSharpZero F base 1 u→
    (∀x,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart x).symm (A.chart x).target)→
    (∀p q,p∈B→q∈B→q∈(extChartAt CutModel p).source→
      let e₀:=extChartAt CutModel p
      P q∈(A.chart (P p)).source ∧ A.chart (P p) (P q)=e₀ q ∧
      ∀t:ℝ,(F.nativeSharp 1).metricAt 0 (P p) (actualAxisRepack.symm (t,e₀ q))=
        c30rGSharpFromOriginal N Qe p 1 (actualAxisRepack.symm (t,e₀ q)))→
    (∀q∈B,|u (P q)|≤H₀)→
    (∀x y,y∈(A.chart x).target→∃ J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀a b,actualFillingPair4 (F.G 1 x y) a b=graphMinkowskiPair (J a) (J b))→
    (∃p:D,
      let y:=A.chart p p
      let G:=(F.nativeSharp 1).metricAt 0 p
      let z:=actualFillingNativeADMRead p y
      let W:=actualAxisRepack.symm ((1:ℝ),C.v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0)→
    ∃w:D→ℝ,ContMDiff CutModel RModel ∞ w ∧
      (∀q∈B,w (P q)=c30rTod5TrueFixedLogarithmicWallHeight c s₀ ((e q).1)) ∧
      ∀y:Y,
        let p:=P (e.symm (s₀,y))
        let G:=(F.nativeSharp 1).metricAt 0 p
        let z:=actualFillingNativeADMRead p (A.chart p p)
        let θ:=c30rTod5TrueComparisonClock (w∘(A.chart p).symm) (H₀+2)
        let n:=stationaryGraphNormalCoord G (actualFillingNativeGraphSlope A (u:D→ℝ) p) z
        fderiv ℝ (w∘(A.chart p).symm) (A.chart p p)=0 ∧
        0<graphActualClockSquare G θ z ∧
        -chartB G z n (graphActualTemporalObserver G θ z)∈Icc 1 M := by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro End E Mt deps
  classical
  have Eo:IsOpen End:=e.continuousOn.isOpen_inter_preimage
    e.open_source (isOpen_lt continuous_const continuous_fst)
  obtain ⟨c₁,c₁p,c₁B,clock⟩:=
    c30rTod5_the_true_log_rim_comparison_clock_pays_actual_positive_pressure_and_the_future_time_one_column_in_every_unchanged_registered_solver_germ
      adm N Qe T Tread Ts Tf End Eo (fun q=>(e q).1) E Mt
  obtain ⟨c₂,c₂p,_,physicalClock⟩:=
    c30rTod5_every_sufficiently_slow_actual_logarithmic_wall_is_a_regular_positive_pressure_clock_in_each_same_retained_original_room
      adm N Qe T Tread End Eo (fun q=>(e q).1) E Mt
  let c:=min c₁ c₂
  have cp:0<c:=lt_min c₁p c₂p
  have cB:c≤1/2:=(min_le_left c₁ c₂).trans c₁B
  let R:=(2*H₀+4)/c+1
  have Rp:1<R:=lt_add_of_pos_left _ (div_pos (by linarith only [Hnonneg]) cp)
  have Rh:2*H₀+3≤c*R:=by
    have A:c*R=2*H₀+4+c:=by dsimp only [R]; field_simp [cp.ne'] <;> ring
    rw [A];linarith only [cp]
  obtain ⟨s₀,sm,Kc,Vo,KV,Bc,VB,into,edge,zero⟩:=
    c30rTod5_one_true_deep_logarithmic_rim_has_the_required_compact_two_edge_comparison_slab_and_one_fixed_open_buffer e m R Rp deep
  let ℓ:=fun q:Q=>(e q).1-s₀
  let K:={q:Q|q∈e.source ∧ |ℓ q|≤R}
  let V:={q:Q|q∈e.source ∧ |ℓ q|<R+1}
  let J:= {q:Q|q∈e.source ∧ |ℓ q|≤R+1}
  have Je:J⊆End:=fun q hq=>⟨hq.1,into q hq⟩
  obtain ⟨F,r,B,B₀,box,be,rp,buf,cov⟩:=
    c30rTod5_every_fixed_old_rim_has_one_finite_original_receiving_atlas_whose_entire_larger_buffers_lie_in_one_original_compact
      K End Kc Eo (KV.trans (VB.trans Je))
  let L:=B∪J
  have LC:IsCompact L:=B₀.union Bc
  have LEnd:L⊆End:=union_subset be Je
  let I:=↥F
  let p:I→Q:=fun i=>i.val.val
  let Awin(i:I):Set SpaceModel:=closedBall ((extChartAt CutModel (p i)) (p i)) (r i.val)
  have aw(i:I):IsCompact (Awin i):=isCompact_closedBall _ _
  have enlarged(i:I)(y:SpaceModel)(yi:y∈ball ((extChartAt CutModel (p i)) (p i)) (2*r i.val)):
      y∈(extChartAt CutModel (p i)).target ∧ (extChartAt CutModel (p i)).symm y∈L:=by
    have Y:=ball_subset_closedBall yi
    exact ⟨(buf i.val i.property).1 Y,Or.inl ((buf i.val i.property).2 ⟨y,Y,rfl⟩)⟩
  have rsmall(i:I):(Awin i)⊆ball ((extChartAt CutModel (p i)) (p i)) (2*r i.val):=
    closedBall_subset_ball (by linarith only [rp i.val])
  let h:=c30rTod5TrueFixedLogarithmicWallHeight c s₀
  let σ:=fun x:M=>E.t x-h (E.ell x)+(H₀+2)
  have hs:ContDiff ℝ ∞ h:=c30rTod5_the_true_fixed_logarithmic_wall_smooth c s₀
  have hc:∀r,|deriv h r|≤c:=c30rTod5_the_true_fixed_logarithmic_wall_uses_no_more_than_its_chosen_real_cone_aperture c s₀ cp.le
  let S:=c30rTod5ActualPhysicalSaturation adm End
  have So:IsOpen S:=c30rTod5_actual_saturation_of_an_open_orbit_room_is_open adm Eo
  have Sdata:=physicalClock h hs (fun r=>(hc r).trans (min_le_right c₁ c₂)) (H₀+2)
  have Sd:ContMDiffOn STModel RModel ∞ σ S:=Sdata.1
  have Sf:∀x∈S,∀v:TVec x,FutureCausal H.g H.timeDirection x v→
      0<actualStationaryRealTangent (mfderiv STModel RModel σ x v):=Sdata.2.1
  have loc (p:Q) (z:SpaceTimeModel)
      (Y:(actualAxisRepack z).2∈(extChartAt CutModel p).target)
      (Q':(extChartAt CutModel p).symm (actualAxisRepack z).2∈End):
      c30rInsideSource H p z ∧ c30rSourceRoom N p z∈S:=by
    let q:=N.product ((actualAxisRepack z).1,(extChartAt CutModel p).symm (actualAxisRepack z).2)
    have Z:q.val∈S:=
      (c30rTod5_the_original_physical_end_saturation_is_independent_of_which_original_affine_product_writes_the_same_orbit adm End q).mpr
        ((N.orbit _ _).symm ▸ Q')
    exact ⟨Y,Z⟩
  obtain ⟨a,b,Ew,Lw,ap,bp,Ep,Lp,prices⟩:=
    c30rTod5_one_actual_fixed_original_stationary_rim_produces_the_full_weighted_reserve_for_all_its_later_registered_solver_germs
      N Qe p Awin aw S So σ Sd Sf H₀ (by
        intro i y hy t ht
        have rd:=enlarged i y (rsmall i hy)
        have Y:(actualAxisRepack (actualAxisRepack.symm (t,y))).2=y:=by
          rw [ContinuousLinearEquiv.apply_symm_apply]
        exact loc (p i) _ (Y.symm ▸ rd.1) (Y.symm ▸ (LEnd rd.2)))
  obtain ⟨M₀,Mp,angle⟩:=
    c30rTod5_the_old_graph_gets_one_true_uniform_rim_angle_from_a_fixed_slab_width_chosen_before_its_finite_ambient_prices.{uD}
      c H₀ R cp cB Hnonneg Rh a b Ew Lw ap bp Ep Lp
  refine ⟨s₀,c,M₀,L,by linarith only [sm,Rp],cp,Mp,LC,LEnd,?_,?_⟩
  · intro y
    exact ⟨Or.inr (VB (KV (interior_subset (zero y).2.1))),(zero y).1⟩
  intro D _ _ _ _ _ _ _ P LP Ps A Fill C u base Z AC read height Lor init
  let O:=End∩P.source
  have Oo:IsOpen O:=Eo.inter P.open_source
  have LO:L⊆O:=fun q hq=>⟨LEnd hq,LP hq⟩
  have VL:V⊆L:=fun q hq=>Or.inr (VB hq)
  have ℓs:ContMDiffOn CutModel RModel ∞ ℓ O:=
    ((deps.mono (fun q hq=>hq.1.1)).sub contMDiffOn_const)
  obtain ⟨Kc',Vo',KV',ell,ellS,ellG,edg',ellK⟩:=
    c30rTod5_one_fixed_true_comparison_slab_and_buffer_lift_inside_its_exact_actual_old_page_with_its_same_logarithmic_germ
      P Ps K V L O Kc Vo LC Oo KV VL LO inter_subset_right ℓ ℓs R edge
  let w:=fun x:D=>c30rTod5TrueFixedLogarithmicWallHeight c 0 (ell x)
  have wS:ContMDiff CutModel RModel ∞ w:=
    (c30rTod5_the_true_fixed_logarithmic_wall_smooth c 0).contMDiff.comp ellS
  have wEq(q:Q)(qL:q∈L):w (P q)=h ((e q).1):=by
    have E₁:ell (P q)=ℓ q:=(ellG (P q) ⟨q,qL,rfl⟩).self_of_nhds.trans
      (congrArg ℓ (P.left_inv (LP qL)))
    change c30rTod5TrueFixedLogarithmicWallHeight c 0 (ell (P q)) =
      c30rTod5TrueFixedLogarithmicWallHeight c s₀ ((e q).1)
    rw [E₁]
    simp only [c30rTod5TrueFixedLogarithmicWallHeight,sub_zero,ℓ]
  have ec(p₀:D):ContDiffOn ℝ ∞ (ell∘(A.chart p₀).symm) (A.chart p₀).target:=
    contMDiffOn_iff_contDiffOn.mp (ellS.comp_contMDiffOn (AC p₀))
  have wc(p₀:D):ContDiffOn ℝ ∞ (w∘(A.chart p₀).symm) (A.chart p₀).target:=
    contMDiffOn_iff_contDiffOn.mp (wS.comp_contMDiffOn (AC p₀))
  obtain ⟨_,uc,sol⟩:=Fill.the_same_normalized_sharp_zero_pays_every_native_room_input base 1 u AC Z
  obtain ⟨P₀,E₀⟩:=sol 0
  let G(p₀:Q):Cov2:=(Fill.nativeSharp 1).metricAt 0 (P p₀)
  let Θ(p₀:Q):SpaceTimeModel→ℝ:=c30rTod5TrueComparisonClock (w∘(A.chart (P p₀)).symm) (H₀+2)
  let Θ₀(p₀:Q):SpaceTimeModel→ℝ:=c30rTod5TrueComparisonClock (h∘(fun q:Q=>(e q).1)∘(extChartAt CutModel p₀).symm) (H₀+2)
  have physicalRoom (p₀:Q)(pl:p₀∈L)
      (U:Set SpaceModel)(Uo:IsOpen U)
      (inU:∀y∈U,y∈(extChartAt CutModel p₀).target ∧ (extChartAt CutModel p₀).symm y∈L):
      let V₂:={z:SpaceTimeModel|(actualAxisRepack z).2∈U}
      U⊆(A.chart (P p₀)).target ∧ IsOpen V₂ ∧ EqOn (G p₀) (c30rGSharpFromOriginal N Qe p₀ 1) V₂ ∧
      EqOn (Θ p₀) (Θ₀ p₀) V₂ ∧ EqOn (σ∘c30rSourceRoom N p₀) (Θ p₀) V₂:=by
    intro V₂
    let D₀:=extChartAt CutModel p₀
    obtain ⟨rec,op,raw,comp⟩:=
      c30rTod5_the_exact_same_original_point_chart_and_old_page_reader_carry_the_whole_true_metric_and_temporal_scalar_on_a_fixed_open_receiving_room
        P (A.chart (P p₀)) p₀ U Uo (fun y hy=>(inU y hy).1)
        (G p₀) (c30rGSharpFromOriginal N Qe p₀ 1) w (h∘(fun q:Q=>(e q).1)) (H₀+2)
        (by
          intro y Y
          let q:=D₀.symm y
          have Y₁: y∈D₀.target:=(inU y Y).1
          have qL:q∈L:=(inU y Y).2
          have Qs:q∈D₀.source:=D₀.map_target Y₁
          obtain ⟨R₁,R₂,R₃⟩:=read p₀ q pl qL Qs
          have readY:D₀ q=y:=D₀.right_inv Y₁
          exact ⟨R₁,R₂.trans readY,wEq q qL,fun t=>by
            have A:=R₃ t
            change G p₀ (actualAxisRepack.symm (t,D₀ q))=
              c30rGSharpFromOriginal N Qe p₀ 1 (actualAxisRepack.symm (t,D₀ q)) at A
            rwa [readY] at A⟩)
    refine ⟨rec,op,raw,comp,?_⟩
    intro z hz
    have plz:=inU (actualAxisRepack z).2 hz
    have zV:c30rInsideSource H p₀ z ∧ D₀.symm (actualAxisRepack z).2∈End:=⟨plz.1,LEnd plz.2⟩
    have same:Θ₀ p₀ z=(σ∘c30rSourceRoom N p₀) z:=(Sdata.2.2 p₀).2.2.2.1 zV
    exact same.symm.trans (comp hz).symm
  have center:
      ∀x∈P '' V,
      let y:=A.chart x x
      let z:=actualFillingNativeADMRead x y
      let g:=(Fill.nativeSharp 1).metricAt 0 x
      let θ:=c30rTod5TrueComparisonClock (w∘(A.chart x).symm) (H₀+2)
      0<graphActualClockSquare g θ z ∧ 0<fderiv ℝ θ z (actualAxisRepack.symm (1,C.v x y)):=by
    rintro x ⟨q,Qv,rfl⟩
    let qC:=extChartAt CutModel q
    let y:=A.chart (P q) (P q)
    let z:=actualFillingNativeADMRead (P q) y
    let U:=qC.target∩qC.symm ⁻¹' V
    have qo:q∈qC.source:=mem_extChartAt_source q
    have rQ:y=qC q:=(read q q (VL Qv) (VL Qv) qo).2.1
    have Uo:IsOpen U:=(continuousOn_extChartAt_symm (I:=CutModel) q).isOpen_inter_preimage (isOpen_extChartAt_target q) Vo
    have Y:y∈U:=by rw [rQ]; exact ⟨qC.map_source qo,by change qC.symm (qC q)∈V; rw [qC.left_inv qo]; exact Qv⟩
    have yZ:(actualAxisRepack z).2=y:=by simp only [z,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
    have Y':(actualAxisRepack z).2∈U:=yZ.symm ▸ Y
    have qV:qC.symm (actualAxisRepack z).2∈End:=LEnd (VL Y'.2)
    have physical:=physicalRoom q (VL Qv) U Uo (fun v hv=>⟨hv.1,VL hv.2⟩)
    have ag:Θ q=ᶠ[𝓝 z]Θ₀ q:=(physical.2.1.eventually_mem Y').mono physical.2.2.2.1
    have Yt:y∈(A.chart (P q)).target:=physical.1 Y
    let v:=actualAxisRepack.symm ((1:ℝ),C.v (P q) y)
    have Vt:0<axisRead (0:Ix4) v:=by
      change 0<(actualAxisRepack v).1
      rw [show actualAxisRepack v=(1,C.v (P q) y) from actualAxisRepack.apply_symm_apply _]
      norm_num
    exact clock h hs (fun r=>(hc r).trans (min_le_left c₁ c₂)) (H₀+2) q z
      ⟨Y'.1,qV⟩ (G q) (Θ q) v (physical.2.2.1 Y') ag (C.actualTimelike (P q) y Yt) Vt
  have Tfull:=c30rTod5_a_true_comparison_clock_keeps_its_positive_pressure_and_future_sign_in_every_old_native_solver_chart_if_paid_at_its_same_center
    A Fill 1 (H₀+2) C w wc (P '' V) center
  have reserve:
      ∀x∈interior (P '' K),∃p₀:D,x∈(A.chart p₀).source ∧
        let y:=A.chart p₀ x
        let g:=(Fill.nativeSharp 1).metricAt 0 p₀
        let θ:=c30rTod5TrueComparisonClock (w∘(A.chart p₀).symm) (H₀+2)
        let u₀:=(u:D→ℝ)∘(A.chart p₀).symm
        C30RLead14OriginalWeightedReserve g θ (actualGraphTiltedRepackImmersion u₀ y) a b Ew Lw:=by
    intro x xx
    obtain ⟨q,qK,eq⟩:=interior_subset xx
    subst x
    have qL:q∈L:=VL (KV qK)
    obtain ⟨i,hi,Qe',yI⟩:=cov q qK
    let k:I:=⟨i,hi⟩
    let a₀:=extChartAt CutModel (p k)
    let y:=a₀ q
    let U:=ball (a₀ (p k)) (2*r i)
    have pL:p k∈L:=VL (KV i.property)
    obtain ⟨xs,yr,_⟩:=read (p k) q pL qL Qe'
    have Y:y∈Awin k:=ball_subset_closedBall yI
    have Yu:y∈U:=rsmall k Y
    have Pread:(A.chart (P (p k))).symm y=P q:=
      (congrArg (A.chart (P (p k))).symm yr.symm).trans ((A.chart (P (p k))).left_inv xs)
    have hU:u (P q)∈Icc (-H₀) H₀:=abs_le.mp (height q qL)
    have room:=physicalRoom (p k) pL U isOpen_ball (enlarged k)
    let z:=actualAxisRepack.symm (u (P q),y)
    have Z:(actualAxisRepack z).2∈U:=by
      change (actualAxisRepack (actualAxisRepack.symm (u (P q),y))).2∈U
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact Yu
    have v:=prices k y Y (u (P q)) hU (G (p k)) (Θ (p k))
      {z':SpaceTimeModel|(actualAxisRepack z').2∈U} room.2.1 Z
      (fun v V=> (room.2.2.1 V).symm) room.2.2.2.2
    refine ⟨P (p k),xs,?_⟩
    change C30RLead14OriginalWeightedReserve (G (p k)) (Θ (p k))
      (actualGraphTiltedRepackImmersion ((u:D→ℝ)∘(A.chart (P (p k))).symm)
        (A.chart (P (p k)) (P q))) a b Ew Lw
    rw [yr]
    change C30RLead14OriginalWeightedReserve (G (p k)) (Θ (p k))
      (actualAxisRepack.symm (u ((A.chart (P (p k))).symm y),y)) a b Ew Lw
    rw [Pread]
    exact v
  have bound:=angle A Fill 1 C u ell ellS.continuous uc ec P₀ E₀ Lor init
    (P '' K) (P '' V) Kc' Vo' KV'
    (by rintro x ⟨q,qs,rfl⟩;exact height q (VL (KV qs))) edg' Tfull reserve
  refine ⟨w,wS,wEq,?_⟩
  intro y pp g z θ nn
  let q:=e.symm (s₀,y)
  have qK:q∈K:=interior_subset (zero y).2.1
  have qV:q∈V:=KV qK
  have pK:pp∈P '' K:=⟨q,qK,rfl⟩
  have pV:pp∈P '' V:=⟨q,qV,rfl⟩
  have ℓ₀:ell pp=0:=(ellK q qK).trans (zero y).2.2
  have r:=bound pp pK (by rw [ℓ₀,abs_zero];exact zero_le_one)
  have temp:0<graphActualClockSquare g θ z:=(center pp pV).1
  have t₀:A.chart pp pp∈(A.chart pp).target:=(A.chart pp).map_source (A.memSource pp)
  have wD:DifferentiableAt ℝ (c30rTod5TrueFixedLogarithmicWallHeight c 0) 0:=
    (c30rTod5_the_true_fixed_logarithmic_wall_smooth c 0).contDiffAt.differentiableAt (by simp)
  have wZ:deriv (c30rTod5TrueFixedLogarithmicWallHeight c 0) 0=0:=by
    rw [c30rTod5_the_true_fixed_logarithmic_wall_has_the_exact_actual_real_derivative]
    simp
  have w₀:HasDerivAt (c30rTod5TrueFixedLogarithmicWallHeight c 0) 0 0:=by
    have w₁:=wD.hasDerivAt
    rw [wZ] at w₁
    exact w₁
  have D₀:HasFDerivAt (c30rTod5TrueFixedLogarithmicWallHeight c 0) (0:ℝ→L[ℝ]ℝ) 0:=by
    convert w₀.hasFDerivAt using 1
    ext v
    simp
  have l₀:(ell∘(A.chart pp).symm) (A.chart pp pp)=0:=by
    change ell ((A.chart pp).symm (A.chart pp pp))=0
    rw [(A.chart pp).left_inv (A.memSource pp)]
    exact ℓ₀
  have ds₀:=((ec pp).contDiffAt ((A.chart pp).open_target.mem_nhds t₀)).differentiableAt (by simp)
  have d₀:HasFDerivAt (c30rTod5TrueFixedLogarithmicWallHeight c 0) (0:ℝ→L[ℝ]ℝ)
      ((ell∘(A.chart pp).symm) (A.chart pp pp)):=l₀.symm ▸ D₀
  have derv:= (d₀.comp (A.chart pp pp) ds₀.hasFDerivAt).fderiv
  have wc0:fderiv ℝ (w∘(A.chart pp).symm) (A.chart pp pp)=0:=by
    change fderiv ℝ ((c30rTod5TrueFixedLogarithmicWallHeight c 0)∘(ell∘(A.chart pp).symm))
      (A.chart pp pp)=0
    rw [derv]
    ext v
    simp
  refine ⟨wc0,temp,?_⟩
  let U₀:=(Fill.nativeSharp 1).registerSameHeight 0 u (fun j=>(uc j).of_le (by simp)) P₀
  have Read (j:D)(v:SpaceModel)(_ : v∈(A.chart j).target):
      (actualAxisRepack (U₀.read j v)).2=v:=by
    change (actualAxisRepack (actualFillingNativeADMRead j v)).2=v
    simp only [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  have Sym (j:D)(v:SpaceModel)(V:v∈(A.chart j).target):
      (U₀.G j (U₀.read j v)).transpose=U₀.G j (U₀.read j v):=by
    change (((Fill.nativeSharp 1).metricAt 0 j (actualFillingNativeADMRead j v))).transpose=
      (Fill.nativeSharp 1).metricAt 0 j (actualFillingNativeADMRead j v)
    rw [Fill.nativeSharpReadsAllOriginalMetricSlots]
    exact Fill.symmetric 1 j v V
  have tgt:A.chart pp pp∈(A.chart pp).target:=(A.chart pp).map_source (A.memSource pp)
  have cmp:=
    ((U₀.the_same_fixed_height_owns_one_continuous_physical_angle_on_the_retained_piece
      w Read (fun p=>(wc p).of_le (by simp)) Sym).2.2 pp (A.chart pp pp) tgt (H₀+2)).2
  rw [(A.chart pp).left_inv (A.memSource pp)] at cmp
  change U₀.writtenFixedComparisonAngle w pp (A.chart pp pp)=
    -chartB g z nn (graphActualTemporalObserver g θ z) at cmp
  change U₀.writtenFixedComparisonAngle w pp (A.chart pp pp)∈Icc 1 M₀ at r
  exact cmp ▸ r

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_fixed_real_original_logarithmic_rim_pays_the_same_old_graph_angle_across_all_later_exact_registered_physical_pages

