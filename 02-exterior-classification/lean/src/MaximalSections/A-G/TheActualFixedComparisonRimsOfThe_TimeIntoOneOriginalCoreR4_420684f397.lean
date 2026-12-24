import C30RTod5OneTrueFixedOriginalPositiveGravityRimGivesTheSameUniformOldGraphAngleOnEveryLaterActuallyRegisteredPhysicalPageR9
import C30RTod5TheActualOldCofinalPagesPreserveTheirLiteralCutAndDoubleForOneSubsequenceLimitOfTheVerySameSolvedHeights
import C30RSeatSpin.OriginalPhysicalTheRetainedWallAtZeroSlopePaysTheSameNativeTimeAngleOfTheOldPhysicalGraphR3
import C30RTod5TheSameOriginalSolvedOldCofinalHeightsAndTheirActualFixedRimsProduceOneUncutOriginalMaximalLimitWithItsMeasuredNormalR3
import C30RTod5TheOnePreciselyRegisteredCofinalMaximalHeightSequenceKeepsAllItsTrueCapAndSwitchFieldsWithUniformHeightsOnOriginalCompacts
import C30RTod5TheFixedDegenerateRatioWindowChoosesItsOwnSmoothComparisonClockWallAtTheSameUniformPhysicalConeApertureR5
import C30RTod5TheOriginalPhysicalEndClocksCanStartAtTheirOwnLateDepthAndMatchTheSameHarmonicReceiptR2
import C30RTod5TheSameLatePhysicalEndClockPacketsGiveOneRealCompactTruncationBookAndItsMatchedOriginalStationaryProductR3


namespace EMClassification.Tod4
open Set Filter Function Topology Metric Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- A genuine fixed temporal radial wall yields a native-time angle
bound for the same old graph in the constant central part of that wall.
The geometric constants are chosen from one physical compact time
cylinder before any genuine late double or its height is inspected. -/
theorem c30rTod5_the_actual_buffered_physical_clock_wall_pays_its_native_old_angle_on_its_constant_center_for_every_later_registered_solution
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (T:M→ℝ)(Tread:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (Ts:ContMDiffOn STModel RModel ∞ T H.outside)
    (Tf:∀p∈H.outside,∀v:TVec p,FutureCausal H.g H.timeDirection p v→
      0<actualStationaryRealTangent (mfderiv STModel RModel T p v))
    (K V B U Rim:Set Q)(Kc:IsCompact K)(Vo:IsOpen V)(Bc:IsCompact B)(Uo:IsOpen U)
    (KV:K⊆V)(VB:V⊆B)(BU:B⊆U)(RimK:Rim⊆K)
    (h:Q→ℝ)(hs:letI:=H.actualOrbitChartedSpace;ContMDiffOn CutModel RModel ∞ h U)
    (plateau:∀q∈Rim,h=ᶠ[𝓝 q](fun _=>h q))
    (off H₀ high low:ℝ)(loP:0<low)(lh:low≤high)
    (σ:M→ℝ)
    (Sd:ContMDiffOn STModel RModel ∞ σ (c30rTod5ActualPhysicalSaturation N U))
    (Sf:∀x∈c30rTod5ActualPhysicalSaturation N U,∀v:TVec x,
      FutureCausal H.g H.timeDirection x v→0<actualStationaryRealTangent (mfderiv STModel RModel σ x v))
    (σread:∀p:H.actualOutsideOpen,H.actualOrbitProjection p∈U→
      σ p.val=T p.val-h (H.actualOrbitProjection p)+off):
    ∃L:Set Q,∃M₀≥1,IsCompact L ∧ B⊆L ∧ L⊆U ∧
      ∀(q₀:Q)(f:Q→ℝ)(O:Set Q)
        (Page:C30RTod5TheSameOldRetainedPageWithItsLiteralOriginalCutAndDouble N Qe q₀ f O),
      L⊆O→(∀q∈L,|f q|≤H₀)→
      (∀q∈K,f q-h q+off≤high)→
      (∀q∈K\interior K,f q-h q+off≤0)→
      (∀q∈Rim,low≤f q-h q+off)→
      letI:=Page.atlas
      letI:=Page.man
      let data:=Page.F.the_same_normalized_sharp_zero_pays_every_native_room_input
        (actualFillingDoubleIncl Page.d true ⟨q₀,Page.zeroInside⟩) 1 Page.u Page.inverseAtlas Page.zero
      let R:=(Page.F.nativeSharp 1).registerSameHeight 0 Page.u
        (fun j=>(data.2.1 j).of_le (by simp)) (data.2.2 0).1
      ∀q∈Rim,R.writtenFixedComparisonAngle (fun _=>0) (Page.P q) (Page.A.chart (Page.P q) (Page.P q))≤M₀:=by
  classical
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  let S:=c30rTod5ActualPhysicalSaturation N U
  have So:IsOpen S:=c30rTod5_actual_saturation_of_an_open_orbit_room_is_open N Uo
  obtain ⟨F,r,B₁,B₀,box,be,rp,buf,cov⟩:=
    c30rTod5_every_fixed_old_rim_has_one_finite_original_receiving_atlas_whose_entire_larger_buffers_lie_in_one_original_compact
      K U Kc Uo (KV.trans (VB.trans BU))
  let L:=B₁∪B
  have LC:IsCompact L:=B₀.union Bc
  have LU:L⊆U:=union_subset be BU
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
  have loc (p:Q) (z:SpaceTimeModel)
      (Y:(actualAxisRepack z).2∈(extChartAt CutModel p).target)
      (Q':(extChartAt CutModel p).symm (actualAxisRepack z).2∈U):
      c30rInsideSource H p z ∧ c30rSourceRoom N p z∈S:=by
    let q:=N.product ((actualAxisRepack z).1,(extChartAt CutModel p).symm (actualAxisRepack z).2)
    have Z:q.val∈S:=
      (c30rTod5_the_original_physical_end_saturation_is_independent_of_which_original_affine_product_writes_the_same_orbit N U q).mpr
        ((N.orbit _ _).symm ▸ Q')
    exact ⟨Y,Z⟩
  obtain ⟨a,b,Ew,Lw,ap,bp,Ep,Lp,prices⟩:=
    c30rTod5_one_actual_fixed_original_stationary_rim_produces_the_full_weighted_reserve_for_all_its_later_registered_solver_germs
      N Qe p Awin aw S So σ Sd Sf H₀ (by
        intro i y hy t ht
        have rd:=enlarged i y (rsmall i hy)
        have Y:(actualAxisRepack (actualAxisRepack.symm (t,y))).2=y:=by
          rw [ContinuousLinearEquiv.apply_symm_apply]
        exact loc (p i) _ (Y.symm ▸ rd.1) (Y.symm ▸ (LU rd.2)))
  let rate:=(3/32:ℝ)*(Lw^((1/2):ℝ))^2
  have rateP:0<rate:=mul_pos (by norm_num) (sq_pos_of_pos (Real.rpow_pos_of_pos Lp _))
  let mag:=c30rLead14OriginalWeightedConstant a b Ew Lw*(high^2+high)
  have magP:0≤mag:=
    mul_nonneg (c30rLead14_original_graph_universal_weight_constant_nonnegative a b Ew Lw ap bp Ep Lp)
      (add_nonneg (sq_nonneg _) (loP.le.trans lh))
  let β:=8+(mag+1)/rate
  have β8:8≤β:=le_add_of_nonneg_right (div_nonneg (add_nonneg magP zero_le_one) rateP.le)
  have margins:mag<(3/32:ℝ)*β*(Lw^((1/2):ℝ))^2:=by
    have e:rate*β=rate*8+mag+1:=by dsimp only [β];field_simp [rateP.ne'] <;> ring
    rw [show (3/32:ℝ)*β*(Lw^((1/2):ℝ))^2=rate*β by dsimp only [rate];ring,e]
    linarith only [rateP]
  let M₀:=Real.exp (Real.log (max (2:ℝ) 1)+β*(Real.log high-Real.log low))
  have M1:1≤M₀:=Real.one_le_exp
    (add_nonneg (Real.log_nonneg (le_max_right _ _))
      (mul_nonneg (by linarith only [β8]) (sub_nonneg.mpr (Real.log_le_log loP lh))))
  refine ⟨L,M₀,M1,LC,(fun _ hx=>Or.inr hx),LU,?_⟩
  intro q₀ f O Page La hf htop hbound hmid
  letI:=Page.t2
  letI:=Page.compact
  letI:=Page.conn
  letI:=Page.ne
  letI:=Page.atlas
  letI:=Page.man
  intro data R₀
  let D:=ActualFillingDouble Page.d
  let P:=Page.P
  let A:=Page.A
  let Fill:=Page.F
  let futureCol:=Page.future
  let u:=Page.u
  let base:=actualFillingDoubleIncl Page.d true ⟨q₀,Page.zeroInside⟩
  have init:=show ∃ p:ActualFillingDouble Page.d,
      let y:=A.chart p p
      let G:=(Fill.nativeSharp 1).metricAt 0 p
      let z:=actualFillingNativeADMRead p y
      let B:=actualAxisRepack.symm ((1:ℝ),futureCol.v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z B (eAxis 0)<0
    from ⟨base,Page.initial⟩
  have LP:L⊆P.source:=Page.source.symm ▸ La
  let O₀:=U∩P.source
  have Oo:IsOpen O₀:=Uo.inter P.open_source
  have LO:L⊆O₀:=fun q hq=>⟨LU hq,LP hq⟩
  have VL:V⊆L:=fun q hq=>Or.inr (VB hq)
  have read(p q:Q)(pL:p∈L)(qL:q∈L)(pq:q∈(extChartAt CutModel p).source):=
    Page.register p q (La pL) (La qL) pq
  have height(q:Q)(hq:q∈L):|u (P q)|≤H₀:=(Page.sameHeight q (La hq)) ▸ hf q hq
  obtain ⟨Kc',Vo',KV',w,wS,wG,_,wK⟩:=
    c30rTod5_one_fixed_true_comparison_slab_and_buffer_lift_inside_its_exact_actual_old_page_with_its_same_logarithmic_germ
      P Page.inverse K V L O₀ Kc Vo LC Oo KV VL LO inter_subset_right h
      (hs.mono inter_subset_left) 0 (fun q _=>abs_nonneg (h q))
  have wEq(q:Q)(qL:q∈L):w (P q)=h q:=
    (wG (P q) ⟨q,qL,rfl⟩).eq_of_nhds.trans (congrArg h (P.left_inv (LP qL)))
  have wc(p₀:ActualFillingDouble Page.d):ContDiffOn ℝ ∞ (w∘(A.chart p₀).symm) (A.chart p₀).target:=
    contMDiffOn_iff_contDiffOn.mp (wS.comp_contMDiffOn (Page.inverseAtlas p₀))
  obtain ⟨P₀,E₀⟩:=data.2.2 0
  let G(p₀:Q):Cov2:=(Fill.nativeSharp 1).metricAt 0 (P p₀)
  let Θ(p₀:Q):SpaceTimeModel→ℝ:=c30rTod5TrueComparisonClock (w∘(A.chart (P p₀)).symm) off
  let Θ₀(p₀:Q):SpaceTimeModel→ℝ:=c30rTod5TrueComparisonClock (h∘(extChartAt CutModel p₀).symm) off
  have physicalRoom (p₀:Q)(pl:p₀∈L)
      (Bwrite:Set SpaceModel)(BwriteOpen:IsOpen Bwrite)
      (inU:∀y∈Bwrite,y∈(extChartAt CutModel p₀).target ∧ (extChartAt CutModel p₀).symm y∈L):
      let V₂:={z:SpaceTimeModel|(actualAxisRepack z).2∈Bwrite}
      Bwrite⊆(A.chart (P p₀)).target ∧ IsOpen V₂ ∧ EqOn (G p₀) (c30rGSharpFromOriginal N Qe p₀ 1) V₂ ∧
      EqOn (Θ p₀) (Θ₀ p₀) V₂ ∧ EqOn (σ∘c30rSourceRoom N p₀) (Θ p₀) V₂:=by
    intro V₂
    let D₀:=extChartAt CutModel p₀
    obtain ⟨rec,op,raw,comp⟩:=
      c30rTod5_the_exact_same_original_point_chart_and_old_page_reader_carry_the_whole_true_metric_and_temporal_scalar_on_a_fixed_open_receiving_room
        P (A.chart (P p₀)) p₀ Bwrite BwriteOpen (fun y hy=>(inU y hy).1)
        (G p₀) (c30rGSharpFromOriginal N Qe p₀ 1) w (h) (off)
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
    let x:=actualAxisRepack z
    let q:=D₀.symm x.2
    let y:=N.product (x.1,q)
    have mem:q∈U:=LU (inU x.2 hz).2
    have eqy:H.actualOrbitProjection y=q:=N.orbit x.1 q
    have ty:T y.val=x.1:=
      ((congrArg Prod.fst (Tread y)).symm.trans (congrArg Prod.fst (N.product.symm_apply_apply (x.1,q))))
    have aim:=σread y (eqy.symm ▸ mem)
    change σ y.val=T y.val-h (H.actualOrbitProjection y)+off at aim
    have a₀:Θ₀ p₀ z=(σ∘c30rSourceRoom N p₀) z:=by
      change x.1-h q+off=σ y.val
      rw [ty,eqy] at aim
      exact aim.symm
    exact a₀.symm.trans (comp hz).symm
  have center:
      ∀x∈P '' V,
      let y:=A.chart x x
      let z:=actualFillingNativeADMRead x y
      let g:=(Fill.nativeSharp 1).metricAt 0 x
      let θ:=c30rTod5TrueComparisonClock (w∘(A.chart x).symm) (off)
      0<graphActualClockSquare g θ z ∧ 0<fderiv ℝ θ z (actualAxisRepack.symm (1,futureCol.v x y)):=by
    rintro x ⟨q,Qv,rfl⟩
    let qC:=extChartAt CutModel q
    let y:=A.chart (P q) (P q)
    let z:=actualFillingNativeADMRead (P q) y
    let U₀:=qC.target∩qC.symm ⁻¹' V
    have qo:q∈qC.source:=mem_extChartAt_source q
    have rQ:y=qC q:=(read q q (VL Qv) (VL Qv) qo).2.1
    have Uo:IsOpen U₀:=(continuousOn_extChartAt_symm (I:=CutModel) q).isOpen_inter_preimage (isOpen_extChartAt_target q) Vo
    have Y:y∈U₀:=by rw [rQ]; exact ⟨qC.map_source qo,by change qC.symm (qC q)∈V; rw [qC.left_inv qo]; exact Qv⟩
    have yZ:(actualAxisRepack z).2=y:=by simp only [z,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
    have Y':(actualAxisRepack z).2∈U₀:=yZ.symm ▸ Y
    have qV:qC.symm (actualAxisRepack z).2∈U:=LU (VL Y'.2)
    have physical:=physicalRoom q (VL Qv) U₀ Uo (fun v hv=>⟨hv.1,VL hv.2⟩)
    have ag:Θ q=ᶠ[𝓝 z]Θ₀ q:=(physical.2.1.eventually_mem Y').mono physical.2.2.2.1
    have Yt:y∈(A.chart (P q)).target:=physical.1 Y
    let v:=actualAxisRepack.symm ((1:ℝ),futureCol.v (P q) y)
    have Vt:0<axisRead (0:Ix4) v:=by
      change 0<(actualAxisRepack v).1
      rw [show actualAxisRepack v=(1,futureCol.v (P q) y) from actualAxisRepack.apply_symm_apply _]
      norm_num
    let X:=c30rSourceRoom N q
    have inside:c30rInsideSource H q z:=Y'.1
    have original:X z∈H.outside:=(N.product ((actualAxisRepack z).1,qC.symm (actualAxisRepack z).2)).property
    have cs:X z∈S:=(loc q z Y'.1 qV).2
    have xS:MDifferentiableAt STModel STModel X z:=(c30rSourceRoomSmooth N q z inside).mdifferentiableAt (by simp)
    have tS:MDifferentiableAt STModel RModel T (X z):=(Ts.contMDiffAt (H.actualOutside_isOpen.mem_nhds original)).mdifferentiableAt (by simp)
    have tr:T∘X=ᶠ[𝓝 z](fun y=>axisRead (0:Ix4) y):=
      Eventually.of_forall (c30rTod5_the_same_matched_original_product_reads_its_own_true_affine_time_in_each_unchanged_four_dimensional_room N T Tread q)
    have eqB(a b:SpaceTimeModel):chartB (G q) z a b=
        H.g (X z) (mfderiv STModel STModel X z a) (mfderiv STModel STModel X z b):=by
      have eq:chartB (G q) z a b=chartB (c30rGSharpFromOriginal N Qe q 1) z a b:=by
        rw [chartB_eval,chartB_eval,physical.2.2.1 Y']
      rw [eq]
      have rm:=c30rTrueSharpChartAllTangentRead N Qe q 1 z inside a b
      rw [c30rSharpIdentityAtOriginalParameter] at rm
      exact rm
    have fw:=c30rTod5_the_actual_retained_affine_coordinate_and_its_own_timelike_column_have_the_original_future_sign
      (H:=H) X z T xS tS tr (Tf (X z) original) (G q) eqB v (futureCol.actualTimelike (P q) y Yt) Vt
    obtain ⟨_,_,_,test,eval⟩:=
      c30rTod5_the_unchanged_actual_rim_room_supplies_its_real_smooth_metric_and_strict_clock_pressure_on_its_whole_original_open_buffer
        N Qe q S So σ Sd Sf
    have heq:Θ q=ᶠ[𝓝 z]σ∘X:=(physical.2.1.eventually_mem Y').mono (fun _ hz=>(physical.2.2.2.2 hz).symm)
    change 0<graphActualClockSquare (G q) (Θ q) z ∧ 0<fderiv ℝ (Θ q) z v
    refine ⟨?_,?_⟩
    · have r:0<graphActualClockSquare (c30rGSharpFromOriginal N Qe q 1) (σ∘X) z:=
        (test z ⟨inside,cs⟩).2.2
      unfold graphActualClockSquare graphActualClockGradient graphActualClockCovector chartPartial at *
      rwa [physical.2.2.1 Y',heq.fderiv_eq]
    · rw [heq.fderiv_eq]
      exact eval z ⟨inside,cs⟩ v fw
  have Tfull:=c30rTod5_a_true_comparison_clock_keeps_its_positive_pressure_and_future_sign_in_every_old_native_solver_chart_if_paid_at_its_same_center
    A Fill 1 (off) futureCol w wc (P '' V) center
  have reserve:
      ∀x∈interior (P '' K),∃p₀:D,x∈(A.chart p₀).source ∧
        let y:=A.chart p₀ x
        let g:=(Fill.nativeSharp 1).metricAt 0 p₀
        let θ:=c30rTod5TrueComparisonClock (w∘(A.chart p₀).symm) (off)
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
  have topMem(x:ActualFillingDouble Page.d)(hx:x∈P '' K):u x-w x+off≤high:=by
    obtain ⟨q,hq,rfl⟩:=hx
    rw [wEq q (VL (KV hq)),←Page.sameHeight q (La (VL (KV hq)))]
    exact htop q hq
  have bd (x:ActualFillingDouble Page.d)(hx:x∈(P '' K)\interior (P '' K)):
      ¬0<u x-w x+off:=by
    obtain ⟨q,hq,rfl⟩:=hx.1
    have closed:q∈K\interior K:=by
      refine ⟨hq,?_⟩
      intro qi
      have pO:IsOpen (P '' interior K):=
        P.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans (KV.trans (VL.trans LP)))
      exact hx.2 ((interior_maximal (image_mono interior_subset) pO) ⟨q,qi,rfl⟩)
    rw [wEq q (VL (KV hq)),←Page.sameHeight q (La (VL (KV hq)))]
    exact not_lt_of_ge (hbound q closed)
  have bound:=c30rTod5_the_actual_sharp_maximal_graph_uses_its_own_rim_and_a_fixed_receiving_atlas_to_pay_its_interior_measured_angle
    A Fill 1 futureCol u w wS.continuous data.2.1 wc P₀ E₀ Page.lorentz init (P '' K) (P '' V)
    Kc' Vo' KV' off a b Ew Lw high β low 1 ap bp Ep Lp β8 loP le_rfl margins Tfull
    topMem (fun x hx abs=>False.elim (bd x hx abs)) reserve
  intro q Qr
  have qK:q∈K:=RimK Qr
  have qV:q∈V:=KV qK
  have qL:q∈L:=VL qV
  have cmp:low≤u (P q)-w (P q)+off:=by rw [wEq q qL,←Page.sameHeight q (La qL)];exact hmid q Qr
  have out:=bound (P q) ⟨q,qK,rfl⟩ cmp
  let e:=extChartAt CutModel q
  let y:=A.chart (P q) (P q)
  have qE:q∈e.source:=mem_extChartAt_source q
  have yy:y=e q:=(read q q qL qL qE).2.1
  let U₀:=e.target∩e.symm ⁻¹' V
  have Uo₀:IsOpen U₀:=(continuousOn_extChartAt_symm (I:=CutModel) q).isOpen_inter_preimage (isOpen_extChartAt_target q) Vo
  have yU:y∈U₀:=by rw [yy]; exact ⟨e.map_source qE,by change e.symm (e q)∈V; rw [e.left_inv qE];exact qV⟩
  have eqW:(w∘(A.chart (P q)).symm)=ᶠ[𝓝 y]h∘e.symm:=by
    filter_upwards [Uo₀.eventually_mem yU] with v hv
    let q':=e.symm v
    have f:=read q q' qL (VL hv.2) (e.map_target hv.1)
    have same:(A.chart (P q)).symm v=P q':=by
      rw [←e.right_inv hv.1,←f.2.1,(A.chart (P q)).left_inv f.1]
    exact (congrArg w same).trans (wEq q' (VL hv.2))
  have eT:y∈e.target:=yU.1
  have id:e.symm y=q:=by rw [yy,e.left_inv qE]
  have con:ContinuousAt e.symm y:=
    (continuousOn_extChartAt_symm (I:=CutModel) q).continuousAt ((isOpen_extChartAt_target q).mem_nhds eT)
  have near:h=ᶠ[𝓝 (e.symm y)](fun _=>h q):=by rw [id];exact plateau q Qr
  have flat:(w∘(A.chart (P q)).symm)=ᶠ[𝓝 y](fun _=>h q):=
    eqW.trans (near.comp_tendsto con)
  have d0:fderiv ℝ (w∘(A.chart (P q)).symm) y=0:=by
    rw [flat.fderiv_eq]
    change fderiv ℝ (Function.const SpaceModel (h q)) y=0
    rw [fderiv_const]
    rfl
  have row:(actualAxisRepack (R₀.read (P q) y)).2=y:=by
    change (actualAxisRepack (actualFillingNativeADMRead (P q) y)).2=y
    simp only [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  have r:=c30rTod5_the_same_actual_old_normal_keeps_its_fixed_rim_angle_when_the_true_wall_slope_is_zero
    R₀ w (P q) y row d0
  rw [←r]
  exact out.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_buffered_physical_clock_wall_pays_its_native_old_angle_on_its_constant_center_for_every_later_registered_solution



namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- At a bounded old terminal (the harmonic end or any positive
surface gravity end), the authentic deep clock and the known
heights of the same old family pay the original native angle on
one whole sphere beyond any prescribed fixed depth. -/
theorem c30rTod5_a_physically_bounded_original_terminal_pays_one_whole_native_time_rim_for_the_same_old_sequence_beyond_every_given_depth
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (T:M→ℝ)(Tread:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (Ts:ContMDiffOn STModel RModel ∞ T H.outside)
    (Tf:∀p∈H.outside,∀v:TVec p,FutureCausal H.g H.timeDirection p v→
      0<actualStationaryRealTangent (mfderiv STModel RModel T p v))
    {Y:Type*}[TopologicalSpace Y][CompactSpace Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y))(b l H₀:ℝ)(h₀:0≤H₀)
    (target:e.target=Ioi b×ˢ(univ:Set Y))
    (depth:letI:=H.actualOrbitChartedSpace;ContMDiffOn CutModel RModel ∞ (fun q:Q=>(e q).1) e.source)
    (clock:∀m≥l,∃E:C30RTod5ActualDeepEndClock adm {q:Q|q∈e.source ∧ m<(e q).1} (fun q=>(e q).1),
      EqOn T E.t (c30rTod5ActualPhysicalSaturation adm {q:Q|q∈e.source ∧ m<(e q).1}))
    (q₀:Q)(f:ℕ→Q→ℝ)(O:ℕ→Set Q)
    (ret:∀K:Set Q,IsCompact K→∀ᶠ n in atTop,K⊆O n)
    (price:∀K:Set Q,IsCompact K→K⊆{q:Q|q∈e.source ∧ l<(e q).1}→
      ∀ᶠ n in atTop,∀q∈K,|f n q|≤H₀):
    ∀a:ℝ,∃s J:ℝ,a<s ∧ 1≤J ∧
      ∀ᶠ n in atTop,∀V:C30RTod5TheSameOldRetainedPageWithItsLiteralOriginalCutAndDouble N Qe q₀ (f n) (O n),
        ∀y:Y,C30RTod5TheActualRetainedOldPageNativeTimeAngle V (e.symm (s,y))≤J:=by
  classical
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro a
  let m:=max a (max b l)
  obtain ⟨E,matchedEvery⟩:=clock m ((le_max_right _ _).trans (le_max_right _ _))
  have deep:∀s>m,∀y:Y,(s,y)∈e.target:=fun s hs y=>by
    rw [target];exact ⟨((le_max_left _ _).trans (le_max_right _ _)).trans_lt hs,mem_univ _⟩
  obtain ⟨s,c,J,B,ms,cp,J₁,BC,Be,rim,apply⟩:=
    c30rTod5_one_fixed_real_original_logarithmic_rim_pays_the_same_old_graph_angle_across_all_later_exact_registered_physical_pages.{uM}
      adm N Qe T Tread Ts Tf e m H₀ h₀ deep E matchedEvery depth
  have Bl:B⊆{q:Q|q∈e.source ∧ l<(e q).1}:=
    fun q hq=>⟨(Be hq).1,((le_max_right _ _).trans (le_max_right _ _)).trans_lt (Be hq).2⟩
  refine ⟨s,J,(le_max_left _ _).trans_lt ms,J₁,?_⟩
  filter_upwards [ret B BC,price B BC Bl] with n retained height
  intro V y
  letI:=V.t2
  letI:=V.compact
  letI:=V.conn
  letI:=V.ne
  letI:=V.atlas
  letI:=V.man
  let D:=ActualFillingDouble V.d
  let p:=V.P (e.symm (s,y))
  let base:=actualFillingDoubleIncl V.d true ⟨q₀,V.zeroInside⟩
  have init:=show ∃x:D,
      let y:=V.A.chart x x
      let G:=(V.F.nativeSharp 1).metricAt 0 x
      let z:=actualFillingNativeADMRead x y
      let W:=actualAxisRepack.symm ((1:ℝ),V.future.v x y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0
    from ⟨base,V.initial⟩
  have BP:B⊆V.P.source:=V.source.symm ▸ retained
  obtain ⟨w,ws,_,angles⟩:=apply V.P BP V.inverse V.A V.F V.future V.u base V.zero V.inverseAtlas
    (fun p q hp hq pq=>V.register p q (retained hp) (retained hq) pq)
    (fun q hq=>(V.sameHeight q (retained hq)) ▸ height q hq) V.lorentz init
  let data:=V.F.the_same_normalized_sharp_zero_pays_every_native_room_input base 1 V.u V.inverseAtlas V.zero
  let R:=(V.F.nativeSharp 1).registerSameHeight 0 V.u (fun j=>(data.2.1 j).of_le (by simp)) (data.2.2 0).1
  let z:=V.A.chart p p
  have read (q:D)(v:SpaceModel)(_ :v∈(V.A.chart q).target):(actualAxisRepack (R.read q v)).2=v:=by
    change (actualAxisRepack (actualFillingNativeADMRead q v)).2=v
    simp only [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  have Sym(q:D)(v:SpaceModel)(hv:v∈(V.A.chart q).target):(R.G q (R.read q v)).transpose=R.G q (R.read q v):=by
    change (((V.F.nativeSharp 1).metricAt 0 q (actualFillingNativeADMRead q v))).transpose=
      (V.F.nativeSharp 1).metricAt 0 q (actualFillingNativeADMRead q v)
    rw [V.F.nativeSharpReadsAllOriginalMetricSlots]
    exact V.F.symmetric 1 q v hv
  have wc(q:D):ContDiffOn ℝ 2 (w∘(V.A.chart q).symm) (V.A.chart q).target:=
    (contMDiffOn_iff_contDiffOn.mp (ws.comp_contMDiffOn (V.inverseAtlas q))).of_le (by simp)
  have zt:z∈(V.A.chart p).target:=(V.A.chart p).map_source (V.A.memSource p)
  have cmp:=((R.the_same_fixed_height_owns_one_continuous_physical_angle_on_the_retained_piece w read wc Sym).2.2 p z zt (H₀+2)).2
  rw [(V.A.chart p).left_inv (V.A.memSource p)] at cmp
  have pay:=angles y
  have eq:=c30rTod5_the_same_actual_old_normal_keeps_its_fixed_rim_angle_when_the_true_wall_slope_is_zero
    R w p z (read p z zt) pay.1
  change R.writtenFixedComparisonAngle (fun _=>0) p z≤J
  have c₀:R.writtenFixedComparisonAngle w p z=_:=cmp
  rw [←eq,c₀]
  exact pay.2.2.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_physically_bounded_original_terminal_pays_one_whole_native_time_rim_for_the_same_old_sequence_beyond_every_given_depth



namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {Q I:Type*}[TopologicalSpace Q][Fintype I] {Y:I→Type*}[∀i,TopologicalSpace (Y i)]

/-- The independent fixed depths chosen by the real comparison walls
give one compact old core around each original point. The single
uniform constant is taken from finitely many actual rims and the
genuine solved pages are not chosen again at those rims. -/
theorem c30rTod5_the_finitely_many_actual_retained_comparison_rims_bound_one_true_compact_old_core_around_every_original_point
    (Book:ActualGraphNativeLogClockCollars Q I)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (room:∀i,(Book.room i:Set Q)=(e i).source)
    (depth:∀i,Book.depth i=fun q=>(e i q).1)
    (D:ℕ→Type*)(A:∀n,D n→Q→ℝ)
    (wall:∀(i:I)(a:ℝ),∃s J:ℝ,a<s ∧
      ∀ᶠ n in atTop,∀V:D n,∀y:Y i,(s,y)∈(e i).target→A n V ((e i).symm (s,y))≤J):
    ∀p:Q,∃s:I→ℝ,
      let K:=c30rTod5SameOriginalCut e s
      IsCompact K ∧ p∈interior K ∧
      (∀i,IsClosed {q:Q|q∈(e i).source ∧ s i≤(e i q).1}) ∧
      ∃J≥1,∀ᶠ n in atTop,∀V:D n,∀i y,(s i,y)∈(e i).target→(e i).symm (s i,y)∈K→
        A n V ((e i).symm (s i,y))≤J:=by
  classical
  intro p
  let a(i:I):ℝ:=max (Book.start i) ((e i p).1)
  choose s J late slopes using (fun i=>wall i (a i))
  have sstart(i:I):Book.start i≤s i:=(le_max_left _ _).trans (late i).le
  have sp(i:I):(e i p).1<s i:=(le_max_right _ _).trans_lt (late i)
  let K:=c30rTod5SameOriginalCut e s
  let dClosed (i:I):Set Q:={q:Q|q∈(e i).source ∧ s i≤(e i q).1}
  have closed (i:I):IsClosed (dClosed i):=by
    change IsClosed ((e i).source ∩ (fun q=>(e i q).1) ⁻¹' Ici (s i))
    rw [←room i,←depth i]
    exact Book.closedHigh i (s i) (sstart i)
  let O:=(⋃i,dClosed i)ᶜ
  have Oo:IsOpen O:=(isClosed_iUnion_of_finite closed).isOpen_compl
  have Osub:O⊆K:=by
    intro q hq n
    obtain ⟨i,h⟩:=mem_iUnion.mp n
    exact hq (mem_iUnion.mpr ⟨i,h.1,h.2.le⟩)
  have pO:p∈O:=by
    intro h
    obtain ⟨i,_,h⟩:=mem_iUnion.mp h
    exact (sp i).not_ge h
  have Kc:IsClosed K:=by
    change IsClosed ((⋃i,{q:Q|q∈(e i).source ∧ s i<(e i q).1})ᶜ)
    have op(i:I):IsOpen {q:Q|q∈(e i).source ∧ s i<(e i q).1}:=by
      change IsOpen ((e i).source ∩ (fun q=>(e i q).1) ⁻¹' Ioi (s i))
      rw [←room i,←depth i]
      exact (Book.above i (s i)).isOpen
    exact (isOpen_iUnion op).isClosed_compl
  let S(i:I):Set Q:=(Book.room i:Set Q)∩(Book.depth i) ⁻¹' Icc (Book.start i) (s i)
  have Sc:IsCompact (⋃i,S i):=
    isCompact_iUnion (fun i=>Book.compactSlab i (s i) (sstart i))
  have compact:IsCompact K:=(Book.initialComplement.union Sc).of_isClosed_subset Kc (by
    intro q hq
    by_cases good:q∈⋃i,(Book.above i (Book.start i):Set Q)
    · obtain ⟨i,ui⟩:=mem_iUnion.mp good
      have qi:q∈(e i).source:=by rw [←room i];exact ui.1
      have low:Book.start i≤Book.depth i q:=ui.2.le
      have hi:(e i q).1≤s i:=le_of_not_gt (fun h=>hq (mem_iUnion.mpr ⟨i,qi,h⟩))
      exact Or.inr (mem_iUnion.mpr ⟨i,ui.1,low,by simpa only [depth i] using hi⟩)
    · exact Or.inl good)
  obtain ⟨j,jh⟩:=(Set.finite_range J).bddAbove
  refine ⟨s,compact,(interior_maximal Osub Oo) pO,closed,max j 1,le_max_right _ _,?_⟩
  filter_upwards [Filter.eventually_all.mpr slopes] with n hn
  intro V i y hy _
  exact (hn i V y hy).trans ((jh (mem_range_self i)).trans (le_max_left _ _))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_finitely_many_actual_retained_comparison_rims_bound_one_true_compact_old_core_around_every_original_point



namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {Q Y:Type*}[TopologicalSpace Q][TopologicalSpace Y][CompactSpace Y]

def c30rTod5OldExtremeRatio (e:OpenPartialHomeomorph Q (ℝ×Y))(ε:ℝ)(q:Q):ℝ:=
  Real.exp (-(e q).1)/ε

def c30rTod5OldExtremeRatioRoom (e:OpenPartialHomeomorph Q (ℝ×Y))(ε:ℝ)(I:Set ℝ):Set Q:=
  {q|q∈e.source ∧ c30rTod5OldExtremeRatio e ε q∈I}

theorem c30rTod5_the_original_extreme_ratio_is_continuous_on_its_actual_old_end_source
    (e:OpenPartialHomeomorph Q (ℝ×Y))(ε:ℝ):
    ContinuousOn (c30rTod5OldExtremeRatio e ε) e.source:=
  (Real.continuous_exp.comp_continuousOn e.continuousOn.fst.neg).div_const ε

theorem c30rTod5_the_true_extreme_ratio_room_is_open_for_every_open_interval
    (e:OpenPartialHomeomorph Q (ℝ×Y))(ε:ℝ)(I:Set ℝ)(op:IsOpen I):
    IsOpen (c30rTod5OldExtremeRatioRoom e ε I):=
  (c30rTod5_the_original_extreme_ratio_is_continuous_on_its_actual_old_end_source e ε).isOpen_inter_preimage e.open_source op

/-- The nested original comparison sets are compact/open in their
true quotient, with a genuine entire central old rim and with
exactly the two physical fixed-ratio boundary components. -/
theorem c30rTod5_one_unmodified_logarithmic_end_supplies_its_compact_positive_ratio_slab_and_both_original_open_buffers
    (e:OpenPartialHomeomorph Q (ℝ×Y))(b a ε:ℝ)(ep:0<ε)
    (et:e.target=Ioi b×ˢ(univ:Set Y))
    (bd:b< -Real.log (16*ε))(dep:a< -Real.log (16*ε)):
    let R:=c30rTod5OldExtremeRatio e ε
    let K:=c30rTod5OldExtremeRatioRoom e ε (Icc (1/4) 4)
    let V:=c30rTod5OldExtremeRatioRoom e ε (Ioo (1/8) 8)
    let B:=c30rTod5OldExtremeRatioRoom e ε (Icc (1/8) 8)
    let U:=c30rTod5OldExtremeRatioRoom e ε (Ioo (1/16) 16)
    let s:= -Real.log ε
    let Rim:={q:Q|q∈e.source ∧ (e q).1=s}
    a<s ∧ b<s ∧ IsCompact K ∧ IsOpen V ∧ IsCompact B ∧ IsOpen U ∧ K⊆V ∧ V⊆B ∧ B⊆U ∧
    Rim⊆K ∧ (∀y:Y,(s,y)∈e.target ∧ e.symm (s,y)∈Rim) ∧
    (∀q∈U,a<(e q).1) ∧ (∀q∈Rim,R q=1) ∧
    (∀q∈K\interior K,R q≤1/4∨4≤R q):=by
  intro R K V B U s Rim
  have hi {d a':ℝ}(ha:0<a'):Real.exp (-d)/ε≤a' ↔ -Real.log (a'*ε)≤d:=by
    rw [div_le_iff₀ ep]
    have eq:Real.exp (Real.log (a'*ε))=a'*ε:=Real.exp_log (mul_pos ha ep)
    conv_lhs => rw [←eq]
    rw [Real.exp_le_exp]
    exact ⟨fun h=>by linarith only [h],fun h=>by linarith only [h]⟩
  have lo {d a':ℝ}(ha:0<a'):a'≤Real.exp (-d)/ε ↔ d≤ -Real.log (a'*ε):=by
    rw [le_div_iff₀ ep]
    have eq:Real.exp (Real.log (a'*ε))=a'*ε:=Real.exp_log (mul_pos ha ep)
    conv_lhs => rw [←eq]
    rw [Real.exp_le_exp]
    exact ⟨fun h=>by linarith only [h],fun h=>by linarith only [h]⟩
  have less {d a':ℝ}(ha:0<a'):Real.exp (-d)/ε<a' ↔ -Real.log (a'*ε)<d:=by
    rw [div_lt_iff₀ ep]
    have eq:Real.exp (Real.log (a'*ε))=a'*ε:=Real.exp_log (mul_pos ha ep)
    conv_lhs => rw [←eq]
    rw [Real.exp_lt_exp]
    exact ⟨fun h=>by linarith only [h],fun h=>by linarith only [h]⟩
  have thin: -Real.log (16*ε)<s:=by
    dsimp only [s]
    linarith only [Real.log_lt_log ep (show ε<16*ε by linarith only [ep])]
  have comp (a' b':ℝ)(ap:0<a')(bp:0<b')(bu:b'≤16):
      IsCompact (c30rTod5OldExtremeRatioRoom e ε (Icc a' b')):=by
    let J:=(Icc (-Real.log (b'*ε)) (-Real.log (a'*ε)))×ˢ(univ:Set Y)
    have js:J⊆e.target:=by
      intro x hx
      rw [et]
      have h:Real.log (b'*ε)≤Real.log (16*ε):=
        Real.log_le_log (mul_pos bp ep) (mul_le_mul_of_nonneg_right bu ep.le)
      exact ⟨bd.trans_le ((by linarith only [h] : -Real.log (16*ε)≤ -Real.log (b'*ε)).trans hx.1.1),mem_univ _⟩
    have id:e.symm '' J=c30rTod5OldExtremeRatioRoom e ε (Icc a' b'):=by
      ext q
      constructor
      · rintro ⟨x,hx,rfl⟩
        refine ⟨e.map_target (js hx),?_⟩
        change Real.exp (-(e (e.symm x)).1)/ε∈Icc a' b'
        rw [e.right_inv (js hx)]
        exact ⟨(lo ap).mpr hx.1.2,(hi bp).mpr hx.1.1⟩
      · rintro ⟨hq,hr⟩
        change Real.exp (-(e q).1)/ε∈Icc a' b' at hr
        exact ⟨e q,⟨⟨(hi bp).mp hr.2,(lo ap).mp hr.1⟩,mem_univ _⟩,e.left_inv hq⟩
    rw [←id]
    exact (isCompact_Icc.prod isCompact_univ).image_of_continuousOn (e.symm.continuousOn.mono js)
  have Vo:IsOpen V:=c30rTod5_the_true_extreme_ratio_room_is_open_for_every_open_interval e ε _ isOpen_Ioo
  have Uo:IsOpen U:=c30rTod5_the_true_extreme_ratio_room_is_open_for_every_open_interval e ε _ isOpen_Ioo
  have both:∀q∈Rim,R q=1:=by
    intro q hq
    change Real.exp (-(e q).1)/ε=1
    rw [hq.2,show -(s:ℝ)=Real.log ε by simp [s],Real.exp_log ep,div_self ep.ne']
  refine ⟨dep.trans thin,bd.trans thin,comp _ _ (by norm_num) (by norm_num) (by norm_num),Vo,
    comp _ _ (by norm_num) (by norm_num) (by norm_num),Uo,?_,?_,?_,?_,?_,?_,both,?_⟩
  · intro q hq
    exact ⟨hq.1,by linarith only [hq.2.1],by linarith only [hq.2.2]⟩
  · intro q hq
    exact ⟨hq.1,hq.2.1.le,hq.2.2.le⟩
  · intro q hq
    exact ⟨hq.1,by linarith only [hq.2.1],by linarith only [hq.2.2]⟩
  · intro q hq
    refine ⟨hq.1,?_⟩
    change R q∈Icc (1/4:ℝ) 4
    rw [both q hq]
    norm_num
  · intro y
    have hy:(s,y)∈e.target:=by rw [et];exact ⟨bd.trans thin,mem_univ _⟩
    exact ⟨hy,e.map_target hy,congrArg Prod.fst (e.right_inv hy)⟩
  · intro q hq
    exact dep.trans ((less (by norm_num:0<(16:ℝ))).mp hq.2.2)
  · intro q hq
    by_contra no
    push_neg at no
    let K₀:=c30rTod5OldExtremeRatioRoom e ε (Ioo (1/4) 4)
    have open₀:IsOpen K₀:=c30rTod5_the_true_extreme_ratio_room_is_open_for_every_open_interval e ε _ isOpen_Ioo
    have sub:K₀⊆K:=fun _ h=>⟨h.1,h.2.1.le,h.2.2.le⟩
    exact hq.2 ((interior_maximal sub open₀) ⟨hq.1.1,no.1,no.2⟩)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_unmodified_logarithmic_end_supplies_its_compact_positive_ratio_slab_and_both_original_open_buffers



namespace EMClassification.Tod4
open Set Filter Function Topology
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped ContDiff Manifold
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The same end clock, depth germ, and quantitative temporal data
on a later retained subset. No time or end geometry is reselected. -/
def C30RTod5ActualDeepEndClock.restrictToSamePhysicalDepth
    {D:RestActualOriginalPhysicalEndReceipt H τ} {U V:Set Q} {d e:Q→ℝ}
    (F:C30RTod5ActualDeepEndClock D U d)(h:V⊆U)(rd:EqOn d e V):
    C30RTod5ActualDeepEndClock D V e := by
  have sat:c30rTod5ActualPhysicalSaturation D V⊆c30rTod5ActualPhysicalSaturation D U:=
    image_mono (preimage_mono h)
  exact {
    t:=F.t
    ell:=F.ell
    tS:=F.tS.mono sat
    ellS:=F.ellS.mono sat
    readEll:=fun p P=>(F.readEll p (h P)).trans (rd P)
    affine:=fun p P=>F.affine p (h P)
    future:=fun x X=>F.future x (sat X)
    c:=F.c
    k:=F.k
    cp:=F.cp
    kp:=F.kp
    frame:=fun x X=>F.frame x (sat X) }

theorem c30rTod5_the_same_original_clock_restricts_to_its_literal_later_fixed_angle_rim_with_the_same_time_function
    {D:RestActualOriginalPhysicalEndReceipt H τ} {U V:Set Q} {d e:Q→ℝ}
    (F:C30RTod5ActualDeepEndClock D U d)(h:V⊆U)(rd:EqOn d e V)
    (T:M→ℝ)(actual:EqOn T F.t (c30rTod5ActualPhysicalSaturation D U)):
    EqOn T (F.restrictToSamePhysicalDepth h rd).t (c30rTod5ActualPhysicalSaturation D V):=
  actual.mono (image_mono (preimage_mono h))

theorem c30rTod5_the_two_original_stationary_products_have_the_same_actual_quotient_coordinate
    (N:RestActualOriginalPhysicalEndReceipt H τ)(p:H.actualOutsideOpen):
    (N.product.symm p).2=H.actualOrbitProjection p:=by
  have h:=N.orbit (N.product.symm p).1 (N.product.symm p).2
  rw [Prod.mk.eta,N.product.apply_symm_apply] at h
  exact h.symm

/-- A genuinely chosen original packet restricts to any sufficiently
late true logarithmic rim of that same packet. The global time germ
there follows from the literal physical zero and both true original
products' affine flow, rather than from another normalized writer. -/
theorem c30rTod5_the_same_original_end_clock_has_its_literal_deep_match_from_its_genuine_zero_cut_and_the_actual_affine_stationary_product
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)
    {I Y:Type*}[TopologicalSpace Y][Finite I]
    (C:ActualGraphNativeLogClockCollars Q I)(i:I)
    (U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y) C i)
    (T:M→ℝ)(clock:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (a:ℝ)(start:U.cut≤a)(J₀:ℝ→Y→M)
    (realZero:∀s>a,∀y,(N.product (0,U.chart.symm (s,y))).val=J₀ s y)
    (packetZero:∀s>a,∀y,U.time.t (J₀ s y)=0):
    let V:={q:Q|q∈U.chart.source ∧ a<(U.chart q).1}
    ∃E:C30RTod5ActualDeepEndClock adm V (fun q=>(U.chart q).1),
      E.t=U.time.t ∧ EqOn T E.t (c30rTod5ActualPhysicalSaturation adm V):=by
  intro V
  have sub:V⊆{q:Q|q∈U.chart.source ∧ U.cut<(U.chart q).1}:=
    fun _ h=>⟨h.1,start.trans_lt h.2⟩
  let E:=U.time.restrictToSamePhysicalDepth (e:=fun q=>(U.chart q).1) sub (fun _ _=>rfl)
  refine ⟨E,rfl,?_⟩
  rintro x ⟨p,hp,rfl⟩
  let q:Q:=H.actualOrbitProjection p
  let t:ℝ:=T p.val
  have qV:q∈V:=by
    change (adm.product.symm p).2∈V at hp
    rwa [c30rTod5_the_two_original_stationary_products_have_the_same_actual_quotient_coordinate] at hp
  let p₀:=N.product (0,q)
  have at0:(adm.product.symm p₀).2∈V:=by
    rw [c30rTod5_the_two_original_stationary_products_have_the_same_actual_quotient_coordinate,N.orbit]
    exact qV
  have back:U.chart.symm ((U.chart q).1,(U.chart q).2)=q:=by
    rw [Prod.mk.eta,U.chart.left_inv qV.1]
  have z:E.t p₀.val=0:=by
    change U.time.t (N.product (0,q)).val=0
    rw [←back,realZero _ qV.2,packetZero _ qV.2]
  have here:N.product (t,q)=p:=by
    rw [←show N.product.symm p=(t,q) from clock p,N.product.apply_symm_apply]
  have move:=E.affine p₀ at0 t
  change E.t (H.flow.eval t p₀.val)=t+E.t p₀.val at move
  rw [←N.flow,here,z,add_zero] at move
  exact move.symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_clock_restricts_to_its_literal_later_fixed_angle_rim_with_the_same_time_function

#print axioms EMClassification.Tod4.c30rTod5_the_same_original_end_clock_has_its_literal_deep_match_from_its_genuine_zero_cut_and_the_actual_affine_stationary_product
