import C30RSeatSpin.OriginalPhysicalTheGenuineReadyPhaseStageCarriesOnlyItsSameNativeReceipts
import C30RSeatSpin.OriginalPhysicalTheSameCofinalPhysicalDoubleAndEarlyActualCutContinueFromTheirNativeOneAngleAndLapseR3
import C30RSeatSpin.OriginalPhysicalTheSameTrueHarmonicComparisonSpherePaysItsAbsoluteAffineAngleFromItsOwnLapseAndTemporalSlotsR2
import C30RTod5EveryActualRetainedHarmonicComparisonSpherePaysItsNativeLapseOnTheSameCompactSolutions
import C30RTod5TheSameCofinalComparisonCutMeetsAllTrueOuterAndInnerPhysicalRadiusPricesAndKeepsItsWholeMarkedSphereR2
import C30RSeatSpin.OriginalPhysicalTheSameActualRetainedFilledPageSuppliesItsOriginalComparisonLAndAllTrueUnchangedContactRoomsR6
import C30RSeatSpin.OriginalPhysicalTheFixedOuterComparisonRoomPaysOneTrueKillingObserverBoundThroughTheZeroSharpParameterR2
import C30RTod5EveryActuallySolvedSharpPhysicalOuterPageHasOneUniformHeightOnItsOriginalHarmonicAnnulusAcrossTheWholePositiveBandR3
import C30RSeatSpin.OriginalPhysicalTheTwoActualInnerMaterialClocksPayTheirOwnAbsoluteNativeAngles
import C30RTod6TheBareOriginalUnitExteriorCarriesOneSolvedOldBookAndEveryRealPositiveCofinalFillingWithItsOwnMaterialFiniteEndPrices
namespace EMClassification.Tod4

open Set Filter Function Topology TopologicalSpace Matrix MeasureTheory ContinuousLinearMap Metric
open C30RSeatEnds ClassificationInput WedgeEdge Tod3.Recovery Tod3.SpinWeak Tod3.StationaryPrimitive
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "SM" => SpaceModel
local notation "ST" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

universe mu su
variable {M:Type mu}{S:Type su}[TopologicalSpace M][TopologicalSpace S]
  [ChartedSpace ST M][ChartedSpace SM S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H
local instance c30rTod2ReadyReceiptsOriginalOrbitChart : ChartedSpace SM Q := H.actualOrbitChartedSpace
local instance c30rTod2ReadyReceiptsOriginalOrbitManifold : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold

private def c30rTod2LiteralPositiveReadUnit (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (C : c≠0) : E≃L[ℝ]E where
  toFun := fun v=>c • v
  invFun := fun v=>c⁻¹ • v
  left_inv := fun v=>by
    change c⁻¹ • (c • v)=v
    rw [smul_smul,inv_mul_cancel₀ C,one_smul]
  right_inv := fun v=>by
    change c • (c⁻¹ • v)=v
    rw [smul_smul,mul_inv_cancel₀ C,one_smul]
  map_add' := fun u v=>smul_add c u v
  map_smul' := fun a v=>by simp only [RingHom.id_apply,smul_smul,mul_comm]
section LocalPayments
variable {D:Type*}[TopologicalSpace D][T2Space D][SecondCountableTopology D]
  [ChartedSpace SM D][IsManifold CutModel ∞ D][CompactSpace D][PreconnectedSpace D]
  [MeasurableSpace D][BorelSpace D][Nonempty D]

def c30rTod2NativePhysicalComparisonLapseOnActualStage
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A)
    (P:OpenPartialHomeomorph Q D)(s:ℝ)(u:D→ℝ)(x:D):ℝ :=
  (c30rTod2OriginalStationaryComparisonL N Qe s (P.symm x))^((1:ℝ)/3) /
    Real.sqrt (actualFillingCenteredNativePressure A (F.nativeSharp s) 0 x (u∘(A.chart x).symm))


private theorem true_outer_stationary_margin
    (N : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H)
    (A : ActualSpatialMetricAtlas D) (F : C30RTod5ActualSameFillingSharpFamily A)
    (P : OpenPartialHomeomorph Q D) (δ : ℝ) (δ₀ : 0≤δ)
    (K : Set Q) (Kc : IsCompact K) (keep : K⊆P.source)
    (raw : ∀ x∈H.outside,c30rOriginalF H x<1)
    (fmin : ℝ) (fminp : 0<fmin)
    (fprice : ∀ q∈K,fmin≤c30rOriginalF H (N.product (0,q)).val)
    (read : ∀ p∈P.source,∀ q∈P.source,q∈(extChartAt CutModel p).source→
      P q∈(A.chart (P p)).source ∧ A.chart (P p) (P q)=(extChartAt CutModel p) q ∧
      ∀ r∈Icc δ (1:ℝ),∀ a:ℝ,(F.nativeSharp r).metricAt 0 (P p)
        (actualAxisRepack.symm (a,(extChartAt CutModel p) q))=
      c30rGSharpFromOriginal N Qe p r (actualAxisRepack.symm (a,(extChartAt CutModel p) q))) :
    ∃ β>0,∀ r∈Icc δ (1:ℝ),∀ x∈P '' K,
      let z:=actualFillingNativeADMRead x (A.chart x x)
      β≤ -chartB ((F.nativeSharp r).metricAt 0 x) z (eAxis 0) (eAxis 0) := by
  let J := Icc δ (1:ℝ)
  let K₁ := P '' K
  let Z := J×ˢK₁
  let L (v : ℝ×D) := c30rTod2OriginalStationaryComparisonL N Qe v.1 (P.symm v.2)
  have all : J⊆Icc (0:ℝ) 1 := fun _ hs=>⟨δ₀.trans hs.1,hs.2⟩
  obtain ⟨LC,LP⟩ :=
    c30rTod2_the_original_L_pulled_to_the_same_actual_retained_page_is_positive_and_jointly_continuous
      N Qe P J all raw
  have pin : K₁⊆P.target := by
    rintro _ ⟨q,hq,rfl⟩
    exact P.map_source (keep hq)
  have Lc : ContinuousOn L Z := LC.mono (fun v hv=>⟨hv.1,pin hv.2⟩)
  have Zc : IsCompact Z := isCompact_Icc.prod (Kc.image_of_continuousOn (P.continuousOn.mono keep))
  by_cases nz : Z.Nonempty
  · obtain ⟨a,ha,hmin⟩:=Zc.exists_isMinOn nz Lc
    have La : 0<L a := LP a.1 ha.1 a.2 (pin ha.2)
    let β:ℝ := (L a)^((1:ℝ)/3)*fmin
    refine ⟨β,mul_pos (Real.rpow_pos_of_pos La _) fminp,?_⟩
    intro r R x X
    obtain ⟨q,qK,rfl⟩:=X
    let x := P q
    let e := extChartAt CutModel q
    let y := A.chart x x
    let z := actualFillingNativeADMRead x y
    let m := (N.product (0,q)).val
    let f := c30rOriginalF H m
    let ℓ := c30rGlobalL Qe r m
    let qr := sharpQ (c30rSourceLambda r) f
    let v : ℝ×D := (r,x)
    have qc := keep qK
    have qe : q∈e.source := mem_extChartAt_source q
    have rows := read q qc q qc qe
    have yq : y=e q := rows.2.1
    have zz : z=actualAxisRepack.symm (0,e q) := by
      change actualAxisRepack.symm (0,y)=_
      rw [yq]
    have zS : c30rInsideSource H q z := by
      change (actualAxisRepack z).2∈e.target
      rw [zz,ContinuousLinearEquiv.apply_symm_apply]
      exact e.map_source qe
    have evt : c30rSourceRoom N q z=m := by
      unfold c30rSourceRoom
      rw [zz,ContinuousLinearEquiv.apply_symm_apply,e.left_inv qe]
    let G := (F.nativeSharp r).metricAt 0 x
    have mr : G z=c30rGSharpFromOriginal N Qe q r z := by rw [zz]; exact rows.2.2 r R 0
    have nread : chartB G z (eAxis 0) (eAxis 0)=c30rGlobalSharpTensor Qe r m (H.T m) (H.T m) := by
      rw [chartB_eval,mr]
      have row : c30rGSharpFromOriginal N Qe q r z 0 0=c30rGlobalSharpTensor Qe r m (H.T m) (H.T m) := by
        have h := c30rEveryChartReadsSameSharpGlobalTensor N Qe q r z zS 0 0
        dsimp only at h
        rw [c30rSourceClockIsOriginal N q z zS,evt] at h
        exact h
      simpa [eAxis] using row
    have ff : f<1 := raw _ (N.product (0,q)).property
    have fp : fmin≤f := fprice q qK
    have fv : 0<f := fminp.trans_le fp
    have vp : v∈Z := ⟨R,⟨q,qK,rfl⟩⟩
    have equality : L v=ℓ := by
      change c30rGlobalL Qe r (N.product (0,P.symm (P q))).val=ℓ
      rw [P.left_inv qc]
    have ll : L a≤ℓ := (hmin vp).trans_eq equality
    have lp : 0<ℓ := La.trans_le ll
    obtain ⟨l0,l1⟩:=c30rLambda_price r (all R)
    have qp : 0<qr := (sharp_parameters_positive _ _ l0 l1 ff).1
    have q1 : qr≤1 := by
      change 1-c30rSourceLambda r*f≤1
      exact sub_le_self _ (mul_nonneg l0 fv.le)
    have Dq : actualPhysicalD H Qe.a Qe.b Qe.ψ r m=ℓ*qr := by
      change _=(actualPhysicalD H Qe.a Qe.b Qe.ψ r m/qr)*qr
      exact (div_mul_cancel₀ _ qp.ne').symm
    have factor : c30rSharpFactor Qe r m=ℓ^((1:ℝ)/3)*qr := by
      change ℓ^(-(2/3):ℝ)*actualPhysicalD H Qe.a Qe.b Qe.ψ r m=_
      rw [Dq,←mul_assoc]
      congr 1
      calc
        ℓ^(-(2/3):ℝ)*ℓ=ℓ^(-(2/3):ℝ)*ℓ^(1:ℝ):=by rw [Real.rpow_one]
        _=ℓ^((1:ℝ)/3):=by rw [←Real.rpow_add lp]; norm_num
    have sharp : -(c30rGlobalSharpTensor Qe r m (H.T m) (H.T m))=ℓ^((1:ℝ)/3)*f/qr := by
      have h := c30rTod5_the_real_sharp_Killing_square_is_the_same_original_positive_radial_weight Qe r (all R) m ff
      change -(c30rGlobalSharpTensor Qe r m (H.T m) (H.T m))=c30rSharpFactor Qe r m*f/qr^2 at h
      rw [h,factor]
      field_simp [qp.ne'] <;> ring
    have low : β≤ℓ^((1:ℝ)/3)*f := mul_le_mul
      (Real.rpow_le_rpow La.le ll (by norm_num)) fp fminp.le (Real.rpow_nonneg lp.le _)
    have scale : ℓ^((1:ℝ)/3)*f≤ℓ^((1:ℝ)/3)*f/qr :=
      (le_div_iff₀ qp).mpr (mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg lp.le _) fv.le) q1)
    change β≤ -chartB G z (eAxis 0) (eAxis 0)
    rw [nread,sharp]
    exact low.trans scale
  · refine ⟨1,one_pos,?_⟩
    intro r R x X
    exact (nz ⟨(r,x),R,X⟩).elim


end LocalPayments

universe uB

set_option maxHeartbeats 0 in
/-- The reference sphere is chosen from the earlier common physical
height bound, before choosing the late filling or any positive
parameter solution. The entire genuine nearby Cartesian buffer that
feeds the original harmonic PDE is retained in the same filling. -/
private theorem the_actual_harmonic_buffer_pays_its_own_lapse
    {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
    [ChartedSpace ST M][ChartedSpace SM S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (k:OpenPartialHomeomorph (C30RBase H) SM)
    (eAF:OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere))(B:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF B)
    (δ:ℝ)(dp:0<δ)(d1:δ≤1)(r₀ B₀:ℝ)(B₀p:0≤B₀)(η:ℝ)(ηp:0<η):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ∃R≥1,
    ∀{T:Type uB}[TopologicalSpace T][T2Space T][ChartedSpace SM T][IsManifold CutModel ∞ T]
      (A:ActualSpatialMetricAtlas T)(F:C30RTod5ActualSameFillingSharpFamily A)
      (P:OpenPartialHomeomorph (C30RBase H) T)(s:ℝ),s∈Icc δ (1:ℝ)→
    ∀ (x₀:T)(u:T→ᵇℝ)(q:C30RBase H),q∈k.source→R<‖k q‖→
    ∀c:ℝ,2*‖k q‖<c→
    (∀y∈k.target,r₀<‖y‖→‖y‖<c→k.symm y∈P.source)→
    (∀y∈k.target,r₀<‖y‖→‖y‖<c→|u (P (k.symm y))|≤B₀)→
    (∀p∈P.source,∀r∈P.source,r∈(extChartAt CutModel p).source→
       let a:=A.chart (P p)
       let e₀:=extChartAt CutModel p
       P r∈a.source ∧ a (P r)=e₀ r ∧ ∀t:ℝ,
       (F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,e₀ r))=
         c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,e₀ r)))→
    (∀p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)→
    C30RTod5ActualNormalizedSharpZero F x₀ s u→
    (∀p y,y∈(A.chart p).target→∃L:ST≃L[ℝ]ST,∀v w,
       chartB ((F.nativeSharp s).metricAt 0 p) (actualAxisRepack.symm (0,y)) v w=graphMinkowskiPair (L v) (L w))→
    let L:=c30rTod2OriginalStationaryComparisonL N Qe s (P.symm (P q))
    let P₀:=actualFillingCenteredNativePressure A (F.nativeSharp s) 0 (P q) (u∘(A.chart (P q)).symm)
    0<P₀ ∧ |L^((1:ℝ)/3)/Real.sqrt P₀-(1+s)/2|<η ∧
      ∀i:Ix3,|fderiv ℝ (u∘(P.symm.trans k).symm) (k q) (endUnitAxis i)|≤η:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  obtain ⟨RJ,RJ1,C,C0,space⟩:=
    c30rTod5_every_actual_positive_sharp_zero_pays_the_true_uniform_small_physical_harmonic_first_jet_on_its_original_unchanged_outer_page
      N Qe unit qa qb qψ k eAF B AF δ dp d1 B₀ B₀p
  obtain ⟨RN,_,e,ep,lapse⟩:=
    c30rTod5_the_true_harmonic_base_lapse_tolerance_is_chosen_before_any_actual_late_filling_carrier
      N Qe unit qa qb qψ k eAF B AF δ η dp ηp
  obtain ⟨S,_,_,_,kt,_,_,_,_⟩:=AF
  let m:=max S r₀
  let R:=max (max RJ RN) (max (4*max m 1) (max (2*C/e) (C/η)))
  have RJle:RJ≤R:=(le_max_left _ _).trans (le_max_left _ _)
  have RNle:RN≤R:=(le_max_right _ _).trans (le_max_left _ _)
  have mR:4*max m 1≤R:=(le_max_left _ _).trans (le_max_right _ _)
  have smR:2*C/e≤R:=((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have nearR:C/η≤R:=((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨R,RJ1.trans RJle,?_⟩
  intro T _ _ _ _ A F P s ss x₀ u q qK far c lc keep heights reg uc sol lor L P₀
  let x:=k q
  let r:=‖x‖
  have rp:0<r:=(zero_lt_one.trans_le (RJ1.trans RJle)).trans far
  have all(y:SM)(hy:y∈ball x (3*r/4)): y∈k.target ∧ k.symm y∈P.source ∧ |u (P (k.symm y))|≤B₀:=by
    rw [mem_ball,dist_eq_norm] at hy
    have ly:r/4<‖y‖:=by
      have h:r≤‖y-x‖+‖y‖:=by
        change ‖x‖≤_
        simpa only [sub_add_cancel,norm_sub_rev x y] using norm_add_le (x-y) y
      linarith only [hy,h]
    have uy:‖y‖<c:=by
      have h:‖y‖≤‖y-x‖+r:=by
        simpa only [sub_add_cancel] using norm_add_le (y-x) x
      linarith only [rp,hy,lc,h]
    have lm:m<‖y‖:=by
      have rr:4*max m 1<r:=mR.trans_lt far
      linarith only [rr,ly,le_max_left m (1:ℝ)]
    have yK:y∈k.target:=by
      rw [kt]
      exact (le_max_left S r₀).trans_lt lm
    exact ⟨yK,keep y yK ((le_max_right S r₀).trans_lt lm) uy,heights y yK ((le_max_right S r₀).trans_lt lm) uy⟩
  have xx:x∈ball x (3*r/4):=mem_ball_self (by positivity)
  have qP:q∈P.source:=by simpa only [x,k.left_inv qK] using (all x xx).2.1
  have jets(i:Ix3):|fderiv ℝ (u∘(P.symm.trans k).symm) (k q) (endUnitAxis i)|≤C/r:=
    space A F P s ss u x (RJle.trans_lt far) all reg uc sol.2.2.1 sol.2.2.2 lor i
  have s₂:C/r≤e/2:=by
    have t:2*C/e<r:=smR.trans_lt far
    exact ((div_lt_iff₀ rp).mpr (show C<e/2*r from by
      have h := (div_lt_iff₀ ep).mp t
      linarith only [h])).le
  have sη:C/r≤η:=by
    apply (div_le_iff₀ rp).mpr
    exact ((div_lt_iff₀ ηp).mp (nearR.trans_lt far)).le.trans_eq (mul_comm _ _)
  have Dv:DifferentiableAt ℝ (u∘(A.chart (P q)).symm) (A.chart (P q) (P q)):=
    ((uc (P q)).contDiffAt ((A.chart (P q)).open_target.mem_nhds
        ((A.chart (P q)).map_source (A.memSource (P q))))).differentiableAt (by simp)
  have Nh:=lapse A F P q qP qK (RNle.trans_lt far) s ss
    (fun z zP zE=>(reg q qP z zP zE).2) u Dv (fun i=>(jets i).trans s₂)
  exact ⟨Nh.1,Nh.2,fun i=>(jets i).trans sη⟩


 
private theorem native_zero_on_deep_retained_mark
    {I T E:Type*}[Finite I][Fintype (Option I)]{Y:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
    [NormedAddCommGroup E][NormedSpace ℝ E]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    {K:Set Q}(d:K→ℝ)
    (A:ActualFillingOriginalInteriorAndTerminalCharts d Q T E)
    (L:(ℝ×E)≃L[ℝ]SM)(R:C30RTod5ActualSameTruncationShellRoster A L (Option I))
    (δ:ℝ)(m:Option I→ℝ)(price:C30RTod5ActualCofinalPhysicalAnnularPriceOnOneFixedParameterBand N B m δ)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R (Icc δ (1:ℝ)))
    (old:Bool×Q)(terminal:T)
    (raw:∀x∈H.outside,c30rOriginalF H x<1):
    let X:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:=C.sameChartedSpace d
    ∀(A':ActualSpatialMetricAtlas X)(F:C30RTod5ActualSameFillingSharpFamily A')
      (j:X→C30RTod5SignedFillIndex H T),
    (∀x,A'.chart x=C.chart (j x))→
    (∀s∈Icc δ (1:ℝ),∀x y,F.G s x y=(W.actualWholePhysicalFill old terminal).actualTensor s (j x) y)→
    ∀s∈Icc δ (1:ℝ),∀x:X,∀i,(x.val.2.val:Q)∈(B.log i).source→
      m i≤(B.log i x.val.2.val).1→
      0<actualFillingCenteredNativePressure A' (F.nativeSharp s) 0 x ((fun _=>0)∘(A'.chart x).symm):=by
  intro X C
  letI:ChartedSpace SM X:=C.sameChartedSpace d
  intro A' F j charts field s hs x i ix deep
  let y:=A'.chart x x
  have xS:x∈(C.chart (j x)).source:=(charts x) ▸ A'.memSource x
  have cy:C.chart (j x) x=y:=
    (congrArg (fun e:OpenPartialHomeomorph X SM=>e x) (charts x)).symm
  have h:=W.actualTemporalOnItsOwnDeepRetainedPoint old terminal B m price s hs (j x) x xS
    (raw _ (N.product (0,x.val.2.val)).property) i ix deep
  rw [cy] at h
  have temp:((F.G s x y)⁻¹) 0 0<0:=by rw [field s hs];exact h
  exact c30rTod2_the_original_temporal_slot_at_one_true_native_center_pays_its_literal_zero_height_pressure A' F s x temp

 
/- The early compact height belongs to every already existing zero of the
same filling. The proof does not use the compact continuation. -/
section StageUse
variable {I:Type*}[Fintype I][Fintype (Option I)]{Y:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
local notation "Ix" => Option I
local notation "YA" => C30RTod5SharpRimAngle Y
local notation "NV" => (C30RTod5SharpRimVectorModel (I:=I))

private abbrev C30RTod2ReadyActualPhase.space
    {N:RestActualOriginalPhysicalEndReceipt H τ}{Qe:ActualNormalizedErnstPotentials H}
    {B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y}{L:(ℝ×Ω)≃L[ℝ]SM}
    {δ:ℝ}{old:Bool×Q}{term:Sigma YA}{κ:I→ℝ}
    {G':letI : ∀j:Ix,ChartedSpace (NV j) (YA j):=B.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=NV) YA}
    {b c h:Ix→ℝ}{q₀:Q}{Tcore:ℝ}(S:C30RTod2ReadyActualPhase N Qe B L δ old term κ G' b c h q₀ Tcore):=
  ActualFillingDouble (S.X.radius∘(Subtype.val:c30rTod2ReadyActualPhaseCut B c→Q))

set_option maxHeartbeats 0 in
theorem c30rTod2_original_phase_stage_has_its_same_paired_core_heights
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(L:(ℝ×Ω)≃L[ℝ]SM)
    (δ:ℝ)(old:Bool×Q)(term:Sigma YA)(κ:I→ℝ)
    (G':letI : ∀j:Ix,ChartedSpace (NV j) (YA j):=B.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=NV) YA)
    (b c h:Ix→ℝ)(q₀:Q)(Tcore:ℝ)(S:C30RTod2ReadyActualPhase N Qe B L δ old term κ G' b c h q₀ Tcore):
    let K:=c30rTod2ReadyActualPhaseCut B c
    let d:=S.X.radius∘(Subtype.val:K→Q)
    let X:=ActualFillingDouble d
    let C:=S.A.closedWrittenDoubleCover.repackNative L
    let x₀:=actualFillingDoubleIncl d true ⟨q₀,S.reference⟩
    letI:=C.sameChartedSpace d
    letI:=C.sameDoubleIsManifold d
    (∀ p,ContMDiffOn 𝓘(ℝ,SM) CutModel ∞ (S.A'.chart p).symm (S.A'.chart p).target) ∧
    letI:MeasurableSpace X:=borel X
    letI:BorelSpace X:=⟨rfl⟩
    letI:Nonempty X:=⟨x₀⟩
    letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
    letI:SecondCountableTopology X:=inferInstanceAs (SecondCountableTopology (ActualFillingDouble d))
    IsFiniteMeasure S.A'.volume ∧
    ∀ r∈Icc δ (1:ℝ),∀u:X→ᵇℝ,C30RTod5ActualNormalizedSharpZero S.F x₀ r u→
      (∀q:K,u (actualFillingDoubleIncl d false q)=u (actualFillingDoubleIncl d true q)) ∧
      ∀x:X,x.val.2.val∈c30rTod2ReadyActualPhaseCut B h→|u x|≤Tcore:=by
  classical
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  intro K d X C x₀
  letI:ChartedSpace SM X:=C.sameChartedSpace d
  letI:IsManifold CutModel ∞ X:=C.sameDoubleIsManifold d
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp S.X.compactCut
  letI:ConnectedSpace K:=isConnected_iff_connectedSpace.mp S.X.connectedCut
  letI:CompactSpace X:=actualFillingDouble_compact d S.A.dcont
  letI:ConnectedSpace X:=actualFillingDouble_connected d S.A.dcont S.X.nonemptyRim
  letI:T2Space X:=inferInstance
  letI:SecondCountableTopology X:=inferInstance
  letI:PseudoMetricSpace X:=TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  letI:MeasurableSpace X:=borel X
  letI:BorelSpace X:=⟨rfl⟩
  letI:Nonempty X:=⟨x₀⟩
  obtain ⟨he,hq,volume⟩:=
    c30rTod5_the_same_selected_double_chart_book_supplies_both_native_smooth_directions_and_its_own_actual_finite_volume
      C inferInstance inferInstance inferInstance inferInstance x₀ S.A' S.j S.frameTag
  letI:IsFiniteMeasure S.A'.volume:=volume
  have outerTime(r:ℝ)(rr:r∈Icc δ (1:ℝ)):∃p:X,S.F.G r p (S.A'.chart p p) 0 0<0:=by
    obtain ⟨p,hp⟩:=S.outer
    exact ⟨p,(hp ⟨r,rr⟩).2.2⟩
  obtain ⟨_,even,_⟩:=
    c30rTod2_the_literal_original_canonical_filling_in_the_common_continuation_atlas_produces_its_same_native_reflection_and_even_solved_graphs_and_comparison_angles
      N Qe d S.A L S.R (Icc δ (1:ℝ)) S.W S.cap S.installed old term S.A' S.F S.j S.frameTag S.readAll he hq S.lor outerTime
  refine ⟨he,volume,?_⟩
  intro r rr u us
  have sides(q:K):u (actualFillingDoubleIncl d false q)=u (actualFillingDoubleIncl d true q):=by
    have eq:=even r rr x₀ u us (actualFillingDoubleIncl d true q)
    rw [actualFillingDouble_reflection_reads_same_incl] at eq
    exact eq
  refine ⟨sides,?_⟩
  have initial : ∃p:X,
    let y:=S.A'.chart p p
    let G:=(S.F.nativeSharp r).metricAt 0 p
    let z:=actualFillingNativeADMRead p y
    let W:=actualAxisRepack.symm ((1:ℝ),(S.U ⟨r,rr⟩).v p y)
    chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0:=by
    obtain ⟨p,atP⟩:=S.outer
    refine ⟨p,?_⟩
    let y:=S.A'.chart p p
    let G:=(S.F.nativeSharp r).metricAt 0 p
    let z:=actualFillingNativeADMRead p y
    let W:=actualAxisRepack.symm ((1:ℝ),(S.U ⟨r,rr⟩).v p y)
    have metr:G z=S.F.G r p y:=S.F.nativeSharpReadsAllOriginalMetricSlots r 0 p y
    have py:y∈(S.A'.chart p).target:=(S.A'.chart p).map_source (S.A'.memSource p)
    have du:IsUnit (G z).det:=isUnit_iff_ne_zero.mpr (metr.symm ▸ (S.F.negative r p y py).ne)
    have raw:((G z)⁻¹) 0 0<0 ∧ G z 0 0<0:=metr.symm ▸ (atP ⟨r,rr⟩).2
    have sy:(G z).transpose=G z:=metr.symm ▸ S.F.symmetric r p y py
    have w0:W=actualAxisRepack.symm ((1:ℝ),c30rTod5ActualUnitTimeSpatialColumn (G z)):=by
      change actualAxisRepack.symm ((1:ℝ),(S.U ⟨r,rr⟩).v p y)=_
      rw [metr,(atP ⟨r,rr⟩).1]
    have sq:chartB G z (eAxis 0) (eAxis 0)=G z 0 0:=by rw [chartB_eval]; simp [eAxis]
    have pair:=c30rTod5_actual_unit_time_column_pairs_as_the_original_clock_not_as_the_Killing_vector G z du raw.1.ne (eAxis 0)
    have sm:chartB G z W (eAxis 0)=chartB G z (eAxis 0) W:=
      c30rLead14_written_symm_of_same_matrix G z W (eAxis 0)
        (fun i j=>(congrArg (fun f:Matrix Ix4 Ix4 ℝ=>f i j) sy).symm)
    refine ⟨sq.trans_lt raw.2,?_⟩
    change chartB G z W (eAxis 0)<0
    rw [sm,w0,pair]
    exact div_neg_of_pos_of_neg (show 0<(eAxis 0) 0 by simp [eAxis]) raw.1
  have uc (p:X):ContDiffOn ℝ 2 (u∘(S.A'.chart p).symm) (S.A'.chart p).target:=
    (contMDiffOn_iff_contDiffOn.mp (us.1.comp_contMDiffOn (he p))).of_le (by simp)
  have ordered:=c30rTod5_one_actual_future_physical_column_orients_every_true_sharp_path_from_the_same_positive_graph
    S.A' S.F r (S.U ⟨r,rr⟩) (u:X→ℝ) uc us.2.2.1 (S.lor r rr) initial
  let t:=fun z:ℝ×X=>z.1-u z.2
  have ahead {v w:ℝ×X}(tr:C30RTod5TrueSharpFilledTimelikeChain S.A' S.F r (S.U ⟨r,rr⟩) v w):t v≤t w:=by
    induction tr with
    | refl => rfl
    | tail _ seg ih =>
      obtain ⟨seg⟩:=seg
      exact ih.trans (c30rTod5_the_actual_sharp_graph_clock_is_monotone_on_one_true_filled_timed_piece
        S.A' S.F r (S.U ⟨r,rr⟩) (u:X→ℝ) u.continuous uc ordered seg)
  have pos (p:K)(hp:p.val∈c30rTod2ReadyActualPhaseCut B h):|u (actualFillingDoubleIncl d true p)|≤Tcore:=by
    obtain ⟨inP,outP⟩:=S.earlyPaths true ⟨r,rr⟩ p hp
    have l:=ahead inP
    have z:=ahead outP
    change -Tcore-u x₀≤0-u (actualFillingDoubleIncl d true p) at l
    change 0-u (actualFillingDoubleIncl d true p)≤Tcore-u x₀ at z
    exact abs_le.mpr ⟨by linarith only [z,us.2.1],by linarith only [l,us.2.1]⟩
  intro x hx
  obtain ⟨⟨v,q⟩,eq⟩:=x.property
  have same:actualFillingDoubleIncl d v q=x:=Subtype.ext eq
  have value:q=x.val.2:=congrArg Prod.snd eq
  have mem:q.val∈c30rTod2ReadyActualPhaseCut B h:=value.symm ▸ hx
  rw [←same]
  cases v with
  | true=>exact pos q mem
  | false=>rw [sides];exact pos q mem

end StageUse
 

section ActualHarmonicPrice
variable {I:Type*}[Fintype I][Fintype (Option I)]{Y:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
local notation "Ix" => Option I
local notation "YA" => C30RTod5SharpRimAngle Y
local notation "NV" => (C30RTod5SharpRimVectorModel (I:=I))

set_option maxHeartbeats 0 in
theorem c30rTod2_the_original_harmonic_height_and_lapse_are_paid_on_the_same_real_phase_ready_stage
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (δ:ℝ)(dp:0<δ)(d1:δ≤1)(η:ℝ)(ηp:0<η)
    (k:OpenPartialHomeomorph Q SM)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (R0:ℝ)(R0p:0<R0)(AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF R0)
    (rad:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q)
    (Bk:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (C:ActualGraphNativeLogClockCollars Q Ix)(room:(C.room none:Set Q)=(Bk.log none).source)
    (depth:C.depth none=fun q=>(Bk.log none q).1)
    (src:(Bk.log none).source=eAF.source)
    (wr:∀q,Bk.log none q=((eAF q).1,ULift.up (eAF q).2))
    (sep:Pairwise (Disjoint on (fun i=>(Bk.log i).source))):
    ∃Kref:Set Q,IsCompact Kref ∧ ∀Tcore:ℝ,0≤Tcore→
      ∃M≥1,∀(L:(ℝ×Ω)≃L[ℝ]SM)(old:Bool×Q)(term:Sigma YA)(κ:I→ℝ)
        (G':letI : ∀j:Ix,ChartedSpace (NV j) (YA j):=Bk.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=NV) YA)
        (b c h:Ix→ℝ)(q₀:Q)(S:C30RTod2ReadyActualPhase N Qe Bk L δ old term κ G' b c h q₀ Tcore),
      Kref⊆c30rTod2ReadyActualPhaseCut Bk h→
      let K:=c30rTod2ReadyActualPhaseCut Bk c
      let d:=S.X.radius∘(Subtype.val:K→Q)
      let X:=ActualFillingDouble d
      let P:=S.P
      let Cn:=S.A.closedWrittenDoubleCover.repackNative L
      let x₀:=actualFillingDoubleIncl d true ⟨q₀,S.reference⟩
      letI:=Cn.sameChartedSpace d
      letI:=Cn.sameDoubleIsManifold d
      ∀s∈Icc δ (1:ℝ),∀u:X→ᵇℝ,C30RTod5ActualNormalizedSharpZero S.F x₀ s u→
      ∀q∈(Bk.log none).source,M<‖k q‖→2*‖k q‖<Real.exp (b none)→
         |c30rTod2NativePhysicalComparisonLapseOnActualStage N Qe S.A' S.F P s u (P q)-(1+s)/2|≤η:=by
  classical
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  let mark:YA none≃ₜActualEndUnitSphere:=Homeomorph.ulift
  have angles(q:Q):((Bk.log none) q).1=(eAF q).1 ∧ mark ((Bk.log none) q).2=(eAF q).2:=by
    rw [wr q]
    exact ⟨rfl,rfl⟩
  obtain ⟨r₀,Kref,L₀,rp,Kc,height⟩:=
    c30rTod5_each_true_positive_parameter_solution_has_one_uniform_harmonic_height_from_its_original_fixed_compact_bound_on_both_real_pages
      N Qe unit qa qb qψ δ dp d1 (inferInstance:T2Space Q) k eAF R0 AF R0p rad C Bk.log Bk.angle none mark src angles sep room depth
  refine ⟨Kref,Kc,?_⟩
  intro Tcore Tp
  let B₀:=Tcore+1
  let B₁:=max (L₀ B₀) 0
  have bp:0<B₀:=by dsimp only [B₀];linarith only [Tp]
  have bc:0≤B₁:=le_max_right _ _
  let r₁:=max r₀ (max R0 1)
  obtain ⟨M,Mp,price⟩:=the_actual_harmonic_buffer_pays_its_own_lapse N Qe unit qa qb qψ k eAF R0 AF δ dp d1 r₁ B₁ bc η ηp
  refine ⟨max M r₁,Mp.trans (le_max_left _ _),?_⟩
  intro L old term κ G' b c h q₀ S Ksub K d X P Cn x₀
  letI:ChartedSpace SM X:=Cn.sameChartedSpace d
  letI:IsManifold CutModel ∞ X:=Cn.sameDoubleIsManifold d
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp S.X.compactCut
  letI:ConnectedSpace K:=isConnected_iff_connectedSpace.mp S.X.connectedCut
  letI:CompactSpace X:=actualFillingDouble_compact d S.A.dcont
  letI:ConnectedSpace X:=actualFillingDouble_connected d S.A.dcont S.X.nonemptyRim
  letI:T2Space X:=inferInstance
  letI:SecondCountableTopology X:=inferInstance
  letI:PseudoMetricSpace X:=TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  letI:MeasurableSpace X:=borel X
  letI:BorelSpace X:=⟨rfl⟩
  letI:Nonempty X:=⟨x₀⟩
  obtain ⟨he,finite,core⟩:=c30rTod2_original_phase_stage_has_its_same_paired_core_heights N Qe Bk L δ old term κ G' b c h q₀ Tcore S
  letI:IsFiniteMeasure S.A'.volume:=finite
  intro s ss u us q qs big near
  obtain ⟨even,coreHeight⟩:=core s ss u us
  let g:=S.cap.gapUnits none
  let e:=c30rTod5OriginalRatioScale true (c none)
  have gg:0<g:=S.cap.gapUnitsPos _
  have eLarge:Real.exp (b none)<2*e:=by
    have late:b none+Real.log 8<c none:=by linarith only [S.Cstart none]
    have h:=Real.exp_lt_exp.mpr late
    rw [Real.exp_add,Real.exp_log (by norm_num:(0:ℝ)<8)] at h
    change Real.exp (b none)<2*(Real.exp (c none)/3)
    linarith only [h,Real.exp_pos (b none)]
  have small:2*g*e<1:=by
    have f:=((S.R.hiLtOpen none).trans (S.switchInside none))
    rw [(S.scales none).2.1,←(S.capRates none).2.2.2.1] at f
    change g*(2*e)<1 at f
    linarith only [f]
  have large:r₀<2*e:=by
    have f: r₁<‖k q‖:=(le_max_right _ _).trans_lt big
    linarith only [((le_max_left _ _):r₀≤r₁),f,norm_nonneg (k q),near,eLarge]
  have low:S.R.lo none=g*e:=by rw [(S.scales none).1,←(S.capRates none).2.2.2.1];rfl
  have high:S.R.hi none=2*g*e:=by
    rw [(S.scales none).2.1,←(S.capRates none).2.2.2.1]
    change g*(2*e)=2*g*e
    ring
  have useH:=height c S.plog S.φ S.X L S.A S.R S.W S.cap S.sourceRead S.entryRead S.installed
    S.label (S.sides none) g gg (fun t=>((S.radial none).2.2.2.2.2 t).trans (S.gapRead none t))
    (S.gapRead none) (S.radial none).2.2.1 (S.radial none).2.1 large small low high
    (S.capRates none).1 (S.capRates none).2.2.2.2 (show S.cap.gapUnits none=g by rfl)
    (S.capRates none).2.2.1 S.polar old term ⟨q₀,S.reference⟩ S.j S.valid S.A' S.frameTag S.volumeGram
    S.F s ss u us even (S.readAll s ss) he B₀ bp (fun x mem=>(coreHeight x (Ksub mem)).trans (by linarith))
  have log(q:Q)(qs:q∈(Bk.log none).source): (Bk.log none q).1=Real.log ‖k q‖:=
    (angles q).1.trans (rad q (src ▸ qs)).1
  have Ksrc:∀y∈k.target,r₁<‖y‖→‖y‖<Real.exp (b none)→
      k.symm y∈(Bk.log none).source ∧ k.symm y∈P.source:=by
    intro y yt ya yb
    obtain ⟨_,_,_,_,_,logSource,_,_,_⟩:=AF
    let p:=k.symm y
    have pk:k p=y:=k.right_inv yt
    have ps:p∈(Bk.log none).source:=by
      rw [src,logSource]
      exact ⟨k.map_target yt,by rw [pk];exact ((le_max_left R0 1).trans (le_max_right r₀ _)).trans_lt ya⟩
    refine ⟨ps,?_⟩
    rw [S.source]
    intro i pi
    have same:i=none:=by
      by_contra ne
      exact Set.disjoint_left.mp (sep ne) pi ps
    subst i
    rw [log p ps,pk,←Real.log_exp (b none)]
    exact Real.log_lt_log ((zero_lt_one.trans_le ((le_max_right R0 1).trans (le_max_right r₀ _))).trans ya) yb
  have ub:∀y∈k.target,r₁<‖y‖→‖y‖<Real.exp (b none)→|u (P (k.symm y))|≤B₁:=by
    intro y yt ya yb
    obtain ⟨sy,py⟩:=Ksrc y yt ya yb
    rw [(S.incl _ py).1]
    apply (useH ⟨k.symm y,S.ret py⟩ sy ?_ true).trans (le_max_left _ _)
    change ‖k (k.symm y)‖∈Ioo r₀ (2*e)
    rw [k.right_inv yt]
    exact ⟨(le_max_left _ _).trans_lt ya,yb.trans eLarge⟩
  obtain ⟨_,_,_,_,_,logSource,_,_,_⟩:=AF
  have qk:q∈k.source:=by
    have r:q∈eAF.source:=src ▸ qs
    rw [logSource] at r
    exact r.1
  have lor(p:X)(y:SM)(hy:y∈(S.A'.chart p).target):∃J:ST≃L[ℝ]ST,∀v w,
      chartB ((S.F.nativeSharp s).metricAt 0 p) (actualAxisRepack.symm (0,y)) v w=graphMinkowskiPair (J v) (J w):=by
    obtain ⟨J,read⟩:=S.lor s ss p y hy
    refine ⟨J,?_⟩
    intro v w
    have atz:((S.F.nativeSharp s).metricAt 0 p) (actualAxisRepack.symm (0,y))=S.F.G s p y:=by
      exact S.F.nativeSharpReadsAllOriginalMetricSlots s 0 p y
    rw [chartB_eval,atz]
    calc
      _=actualFillingPair4 (S.F.G s p y) w v:=by
        simp only [actualFillingPair4,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _=graphMinkowskiPair (J w) (J v):=read w v
      _=graphMinkowskiPair (J v) (J w):=by simp only [graphMinkowskiPair,mul_comm]
  have a:=price S.A' S.F P s ss x₀ u q qk ((le_max_left _ _).trans_lt big) (Real.exp (b none)) near
    (fun y yt ya yb=>(Ksrc y yt ya yb).2) ub (fun p hp y hy ye=>let a:=S.reg p hp y hy ye;⟨a.1,a.2.1,a.2.2 s ss⟩)
    (fun p=>contMDiffOn_iff_contDiffOn.mp (us.1.comp_contMDiffOn (he p))) us lor
  exact a.2.1.le

end ActualHarmonicPrice
 

section ActualPositiveHeight
variable {I:Type*}[Fintype I][rosterFinite : Fintype (Option I)]{Y:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
local notation "Ix" => Option I
local notation "YA" => C30RTod5SharpRimAngle Y
local notation "NV" => (C30RTod5SharpRimVectorModel (I:=I))

private abbrev c30rTod2DefaultRosterOfTheOriginalPositiveHeight {J:Type*}[Fintype J] : Fintype (Option J):=inferInstance

set_option maxHeartbeats 0 in
theorem c30rTod2_the_same_phase_stage_pays_the_true_positive_end_height_from_its_earlier_original_rim
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (Bk:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (C:ActualGraphNativeLogClockCollars Q Ix)
    (G:letI : ∀j:Ix,ChartedSpace (NV j) (YA j):=Bk.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=NV) YA)
    (tr:∀i:Ix,YA i→ℝ×ℝ×ℝ)(κ:I→ℝ)(i:I)(hi:0<κ i)
    (start d₀:ℝ)
    (height:letI (j:I):ChartedSpace Ω (Y j):=Bk.ch (some j);
      C30RTod6TheActualSharpPositiveEndHasItsUniformTwoPageHeightFromOnlyOneTrueRimTrace N Qe Bk i (κ i) C d₀ start G tr):
    letI : ∀j:Ix,ChartedSpace (NV j) (YA j):=Bk.ch
    let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun j:Ix=>j.isSome) tr
    ∃b₀:ℝ, max start (C.start (some i))<b₀ ∧ Real.exp (-b₀)<d₀ ∧
      let Kref:=(Bk.log (some i)).symm '' ({b₀}×ˢ(univ:Set (Y i)))
      IsCompact Kref ∧
      ∀(L:(ℝ×Ω)≃L[ℝ]SM)(δ:ℝ)(d₁:δ≤1)(dp:0≤δ)(old:Bool×Q)(term:Sigma YA)
        (b c h:Ix→ℝ)(q₀:Q)(Tcore:ℝ)(S:C30RTod2ReadyActualPhase N Qe Bk L δ old term κ G' b c h q₀ Tcore),
      Kref⊆c30rTod2ReadyActualPhaseCut Bk h→b₀+Real.log 4<c (some i)→b₀≤b (some i)→
      let K:=c30rTod2ReadyActualPhaseCut Bk c
      let d:=S.X.radius∘(Subtype.val:K→Q)
      let X:=ActualFillingDouble d
      let Cn:=S.A.closedWrittenDoubleCover.repackNative L
      let x₀:=actualFillingDoubleIncl d true ⟨q₀,S.reference⟩
      letI:=Cn.sameChartedSpace d
      letI:=Cn.sameDoubleIsManifold d
      ∀s∈Icc δ (1:ℝ),∀u:X→ᵇℝ,C30RTod5ActualNormalizedSharpZero S.F x₀ s u→
        ∀x:X,x.val.2.val∈(Bk.log (some i)).source ∧ b₀≤(Bk.log (some i) x.val.2.val).1→
        |u x|≤Tcore+5*(Real.exp (-b₀))^(1/2:ℝ):=by
  classical
  have sameRoster:rosterFinite=c30rTod2DefaultRosterOfTheOriginalPositiveHeight (J:=I):=Subsingleton.elim _ _
  subst rosterFinite
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  letI:∀j:Ix,ChartedSpace (NV j) (YA j):=Bk.ch
  letI(j:I):ChartedSpace Ω (Y j):=Bk.ch (some j)
  intro G'
  obtain ⟨b₀,bl,br,Kc,mem,proved⟩:=height
  refine ⟨b₀,bl,br,Kc,?_⟩
  intro L δ d₁ dp old term b c h q₀ Tcore S hold late deep K d X Cn x₀
  letI:ChartedSpace SM X:=Cn.sameChartedSpace d
  letI:IsManifold CutModel ∞ X:=Cn.sameDoubleIsManifold d
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp S.X.compactCut
  letI:ConnectedSpace K:=isConnected_iff_connectedSpace.mp S.X.connectedCut
  letI:ConnectedSpace X:=actualFillingDouble_connected d S.A.dcont S.X.nonemptyRim
  let j:Ix:=some i
  have hkind:S.cap.kind j=.nondegenerate:=by
    exact (S.capRates j).1.trans (if_neg hi.ne')
  have htime:S.cap.timeUnits j=1:=(S.capRates j).2.2.2.2
  have hκ:S.cap.κ j=κ i:=(S.capRates j).2.1
  have hscale:S.cap.scale j=4*Real.exp (-c j):=(S.capRates j).2.2.1
  have gapRead:S.cap.gapUnits j=(c30rTod5PhysicalDepthGap false (c j) (b j))⁻¹:=(S.capRates j).2.2.2.1
  have hl:S.R.lo j=S.cap.gapUnits j*(4*Real.exp (-c j))/4:=by
    calc
      _=(c30rTod5PhysicalDepthGap false (c j) (b j))⁻¹*((4*Real.exp (-c j))/4):=(S.scales j).1
      _=S.cap.gapUnits j*((4*Real.exp (-c j))/4):=congrArg (fun g:ℝ=>g*((4*Real.exp (-c j))/4)) gapRead.symm
      _=_:=by ring
  have hh:S.R.hi j=3*S.cap.gapUnits j*(4*Real.exp (-c j))/4:=by
    calc
      _=(c30rTod5PhysicalDepthGap false (c j) (b j))⁻¹*(3*(4*Real.exp (-c j))/4):=(S.scales j).2.1
      _=S.cap.gapUnits j*(3*(4*Real.exp (-c j))/4):=congrArg (fun g:ℝ=>g*(3*(4*Real.exp (-c j))/4)) gapRead.symm
      _=_:=by ring
  have oldGap(t:ℝ):S.φ j t=S.cap.gapUnits j*(Real.exp (-t)-Real.exp (-c j)):=S.gapRead j t
  have newGap(t:ℝ):S.plog j t=S.cap.gapUnits j*(Real.exp (-t)-Real.exp (-c j)):=
    ((S.radial j).2.2.2.2.2 t).trans (oldGap t)
  obtain ⟨he,_,core⟩:=c30rTod2_original_phase_stage_has_its_same_paired_core_heights N Qe Bk L δ old term κ G' b c h q₀ Tcore S
  intro s ss u us
  have paid:=proved c b S.plog S.φ S.X L S.A S.R (Icc δ (1:ℝ)) S.cap S.W
    ⟨d₁,le_rfl⟩ s ss ⟨dp.trans ss.1,ss.2⟩ late deep S.sourceRead S.entryRead S.W.native
    (S.sides j) S.label oldGap (S.radial j).2.2.2.2.1 newGap S.installed hkind htime hκ hscale hl hh
    (fun x t y _ _=>let ww:=S.capFields ⟨j,x⟩ (t,y);⟨ww.1,ww.2.1,ww.2.2.1⟩)
    old term S.A' S.F x₀ u us he S.j S.frameTag (S.readAll s ss) Tcore
  exact paid (fun x hx hdepth=>(core s ss u us).2 x (hold (mem _ hx.1 hdepth)))

end ActualPositiveHeight
 

section MeasuredStageConclusion
variable {I:Type*}[Fintype I][Fintype (Option I)]{Y:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
local notation "Ix" => Option I
local notation "YA" => C30RTod5SharpRimAngle Y
local notation "NV" => (C30RTod5SharpRimVectorModel (I:=I))

set_option maxHeartbeats 0 in
theorem c30rTod2_the_same_phase_ready_double_pays_every_positive_root_on_its_genuine_earlier_comparison_cut
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (Bk:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(L:(ℝ×Ω)≃L[ℝ]SM)
    (δ η:ℝ)(dp:0<δ)(dl:δ<1)(ηp:0<η)(ηsmall:2*η+η^2<δ*(1+δ)^3/4)
    (old:Bool×Q)(term:Sigma YA)(κ:I→ℝ)
    (G':letI : ∀j:Ix,ChartedSpace (NV j) (YA j):=Bk.ch; C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=NV) YA)
    (b c h:Ix→ℝ)(q₀:Q)(Tcore:ℝ)(S:C30RTod2ReadyActualPhase N Qe Bk L δ old term κ G' b c h q₀ Tcore)
    (raw:∀p∈H.outside,c30rOriginalF H p<1)
    (m cCmp:Ix→ℝ)(early:∀i,cCmp i<b i)(deep:∀i,m i<cCmp i)
    (price:C30RTod5ActualCofinalPhysicalAnnularPriceOnOneFixedParameterBand N Bk m δ)
    {φ:Ix→ℝ→ℝ}(cut:C30RTod5SamePhysicalCutRadius Bk.log cCmp φ)
    (high:∀i,IsClosed {q:Q|q∈(Bk.log i).source∧cCmp i≤(Bk.log i q).1})
    (sep:Pairwise (Disjoint on (fun i=>(Bk.log i).source)))
    (marks:∀i (y:YA i),(cCmp i,y)∈(Bk.log i).target ∧ (Bk.log i).symm (cCmp i,y)∈c30rTod2ReadyActualPhaseCut Bk cCmp):
    let K:=c30rTod2ReadyActualPhaseCut Bk c
    let Kcmp:=c30rTod2ReadyActualPhaseCut Bk cCmp
    let d:=S.X.radius∘(Subtype.val:K→Q)
    let X:=ActualFillingDouble d
    let Cn:=S.A.closedWrittenDoubleCover.repackNative L
    let x₀:=actualFillingDoubleIncl d true ⟨q₀,S.reference⟩
    letI:=Cn.sameChartedSpace d
    letI:=Cn.sameDoubleIsManifold d
    let P:=S.P
    let Qout:=(Bk.log none).symm '' ({cCmp none}×ˢ(univ:Set (YA none)))
    let Lb:=fun s x=>c30rTod2OriginalStationaryComparisonL N Qe s (P.symm x)
    (∀q∈Qout,(1/2:ℝ)≤c30rOriginalF H (N.product (0,q)).val)→
    (∀ r∈Icc δ (1:ℝ),∀u:X→ᵇℝ,C30RTod5ActualNormalizedSharpZero S.F x₀ r u→
      ∀q∈Qout,|c30rTod2NativePhysicalComparisonLapseOnActualStage N Qe S.A' S.F P r u (P q)-(1+r)/2|≤η)→
    (∀i:I,∀ r∈Icc δ (1:ℝ),∀u:X→ᵇℝ,C30RTod5ActualNormalizedSharpZero S.F x₀ r u→
      ∀y:Y i,|c30rTod2NativePhysicalComparisonLapseOnActualStage N Qe S.A' S.F P r u (P ((Bk.log (some i)).symm (cCmp (some i),y)))|≤η)→
    (∀he:∀p,ContMDiffOn 𝓘(ℝ,SM) CutModel ∞ (S.A'.chart p).symm (S.A'.chart p).target,
      ∀i:I,∃mᵢ≥1,∀r∈Icc δ (1:ℝ),∀u:X→ᵇℝ,∀us:C30RTod5ActualNormalizedSharpZero S.F x₀ r u,
        ∀y:Y i,
          let p:=P ((Bk.log (some i)).symm (cCmp (some i),y))
          let uc (x:X):ContDiffOn ℝ 2 (u∘(S.A'.chart x).symm) (S.A'.chart x).target:=
            (contMDiffOn_iff_contDiffOn.mp (us.1.comp_contMDiffOn (he x))).of_le (by simp)
          |((S.F.nativeSharp r).registerSameHeight 0 u uc us.2.2.1).writtenFixedComparisonAngle
             (fun _=>0) p (S.A'.chart p p)|≤mᵢ)→
    ∀r∈Icc δ (1:ℝ),∃u,C30RTod5ActualNormalizedSharpZero S.F x₀ r u ∧
      ∀x∈P '' Kcmp,0<c30rTod5NativeSharpContactGap S.F Lb r u x:=by
  classical
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  intro K Kcmp d X Cn x₀
  letI:ChartedSpace SM X:=Cn.sameChartedSpace d
  letI:IsManifold CutModel ∞ X:=Cn.sameDoubleIsManifold d
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp S.X.compactCut
  letI:ConnectedSpace K:=isConnected_iff_connectedSpace.mp S.X.connectedCut
  have xc:CompactSpace X:=actualFillingDouble_compact d S.A.dcont
  have xn:ConnectedSpace X:=actualFillingDouble_connected d S.A.dcont S.X.nonemptyRim
  have xt:T2Space X:=inferInstance
  have xs:SecondCountableTopology X:=inferInstance
  letI:=xc
  letI:=xn
  letI:=xt
  letI:=xs
  letI:PseudoMetricSpace X:=TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  letI:MeasurableSpace X:=borel X
  letI:BorelSpace X:=⟨rfl⟩
  letI:Nonempty X:=⟨x₀⟩
  intro P Qout Lb fOuter lapOuter lapInner ang
  let Xout:=P '' Qout
  have targ:({cCmp none}×ˢ(univ:Set (YA none)))⊆(Bk.log none).target:=by
    rintro ⟨s,y⟩ ⟨hs,_⟩
    change s=cCmp none at hs
    subst s
    exact (marks none y).1
  have Qkeep:Qout⊆Kcmp:=by
    rintro _ ⟨⟨s,y⟩,⟨hs,_⟩,rfl⟩
    change s=cCmp none at hs
    subst s
    exact (marks none y).2
  have keep:Kcmp⊆P.source:=S.keep cCmp early
  have Qc:IsCompact Qout:=(isCompact_singleton.prod isCompact_univ).image_of_continuousOn
    ((Bk.log none).continuousOn_symm.mono targ)
  have Xc:IsCompact Xout:=Qc.image_of_continuousOn (P.continuousOn.mono (Qkeep.trans keep))
  have Xt:Xout⊆P.target:=by
    rintro _ ⟨q,hq,rfl⟩
    exact P.map_source (keep (Qkeep hq))
  obtain ⟨LC,Lp⟩:=c30rTod2_the_original_L_pulled_to_the_same_actual_retained_page_is_positive_and_jointly_continuous
    N Qe P (Icc δ (1:ℝ)) (fun s hs=>⟨dp.le.trans hs.1,hs.2⟩) raw
  obtain ⟨β,bp,Killing⟩:=true_outer_stationary_margin N Qe S.A' S.F P δ dp.le Qout Qc (Qkeep.trans keep)
    raw (1/2) (by norm_num) fOuter S.reg
  have nativeZero(s:ℝ)(ss:s∈Icc δ (1:ℝ))(x:X)(xx:x∈Xout):
      0<actualFillingCenteredNativePressure S.A' (S.F.nativeSharp s) 0 x ((fun _=>0)∘(S.A'.chart x).symm):=by
    obtain ⟨q,⟨⟨r,y⟩,⟨hr,_⟩,rfl⟩,rfl⟩:=xx
    change r=cCmp none at hr
    subst r
    let p:Q:=(Bk.log none).symm (cCmp none,y)
    have pp:p∈P.source:=keep (marks none y).2
    have id:(P p).val.2.val=p:=by rw [(S.incl p pp).1];rfl
    refine native_zero_on_deep_retained_mark N Qe Bk d S.A L S.R δ m price S.W old term raw
      S.A' S.F S.j S.frameTag S.readAll s ss (P p) none (id.symm ▸ (Bk.log none).map_target (marks none y).1) ?_
    rw [id,(Bk.log none).right_inv (marks none y).1]
    exact (deep none).le
  have lap(s:ℝ)(ss:s∈Icc δ (1:ℝ))(u:X→ᵇℝ)(sol:C30RTod5ActualNormalizedSharpZero S.F x₀ s u)
    (x:X)(xx:x∈Xout):|c30rTod2NativePhysicalComparisonLapseOnActualStage N Qe S.A' S.F P s u x-(1+s)/2|≤η:=by
    obtain ⟨q,qQ,rfl⟩:=xx
    exact lapOuter s ss u sol q qQ
  refine c30rTod2_the_same_installed_original_double_uses_its_actual_old_seed_and_its_retained_native_page_to_continue_from_one_true_angle_per_original_mark
    N Qe Bk d xc xt xs xn S.A L S.R δ η dp dl ηp.le ηsmall S.W S.cap S.installed old term m cCmp deep
    price cut high sep P keep S.ret (fun q hq=>(S.incl q hq).1) (fun q hq=>(S.incl q hq).2) raw x₀
    S.A' S.F S.j S.U S.frameTag S.readAll S.joint S.Uc S.lor S.outer S.u₁ S.seed S.t S.paths S.reg ?_ ?_
  · intro s ss u us i y hy
    cases i with
    | none=>exact Or.inl (lapOuter s ss u us _ ⟨(cCmp none,y),⟨rfl,mem_univ _⟩,rfl⟩)
    | some i=>exact Or.inr (lapInner i s ss u us y)
  · intro he i
    cases i with
    | none=>
      obtain ⟨M,Mp,paid⟩:=
        c30rTod2_the_same_actual_compact_harmonic_positive_mark_gets_its_native_absolute_affine_observation_from_its_true_stationary_margin_and_physical_base_lapse
          S.A' S.F δ η ηp.le Xout Xc Lb (LC.mono (fun z hz=>⟨hz.1,Xt hz.2⟩))
          (fun s ss x hx=>Lp s ss x (Xt hx)) x₀ he S.joint S.lor β bp Killing nativeZero
          (fun s ss u sol x hx=>Or.inl (lap s ss u sol x hx))
      exact ⟨M,Mp,fun r rr u us y _=>paid r rr u us _ ⟨_,⟨(cCmp none,y),⟨rfl,mem_univ _⟩,rfl⟩,rfl⟩⟩
    | some i=>
      obtain ⟨M,Mp,paid⟩:=ang he i
      exact ⟨M,Mp,fun r rr u us y _=>paid r rr u us y⟩

end MeasuredStageConclusion
 

section FinalPositiveBand
variable {I:Type*}[Fintype I][Fintype (Option I)]{Y:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
local notation "Ix" => Option I
local notation "YA" => C30RTod5SharpRimAngle Y
local notation "NV" => (C30RTod5SharpRimVectorModel (I:=I))

private abbrev stagedDoubleSpace
    {N:RestActualOriginalPhysicalEndReceipt H τ}{Qe:ActualNormalizedErnstPotentials H}
    {Bk:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y}{L:(ℝ×Ω)≃L[ℝ]SM}
    {δ:ℝ}{old:Bool×Q}{term:Sigma YA}{κ:I→ℝ}
    {G':letI : ∀j:Ix,ChartedSpace (NV j) (YA j):=Bk.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=NV) YA}
    {b c h:Ix→ℝ}{q₀:Q}{Tcore:ℝ}(S:C30RTod2ReadyActualPhase N Qe Bk L δ old term κ G' b c h q₀ Tcore):=
  ActualFillingDouble (S.X.radius∘(Subtype.val:c30rTod2ReadyActualPhaseCut Bk c→Q))

/-- This is the precise measure of the one true affine observation, taken
on the very native maximal graph with its own two-jet within the native
open chart. Its proof arguments carry no extra geometric choices. -/
def actualStageZeroAngle {E:Type*}[TopologicalSpace E][ChartedSpace SM E][IsManifold CutModel ∞ E]
    (A:ActualSpatialMetricAtlas E)(F:C30RTod5ActualSameFillingSharpFamily A)
    (p₀:E)(r:ℝ)(u:E→ᵇℝ)(root:C30RTod5ActualNormalizedSharpZero F p₀ r u)
    (he:∀p,ContMDiffOn 𝓘(ℝ,SM) CutModel ∞ (A.chart p).symm (A.chart p).target)(x:E):ℝ:=
  let uc(p:E):ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target:=
    (contMDiffOn_iff_contDiffOn.mp (root.1.comp_contMDiffOn (he p))).of_le (by simp)
  |((F.nativeSharp r).registerSameHeight 0 u uc root.2.2.1).writtenFixedComparisonAngle (fun _=>0) x (A.chart x x)|

set_option maxHeartbeats 0 in
/-- Simultaneous use of the actual small sphere measurements. A possible
bad index is filled by its own original s=1 maximal solution, not a graph
whose existence would use the continuation being proved. -/
private theorem actual_cofinal_sphere_prices_imply_same_band_roots_after_one_late_index
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (Bk:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(L:(ℝ×Ω)≃L[ℝ]SM)
    (δ η:ℝ)(dp:0<δ)(dl:δ<1)(ηp:0<η)(ηsmall:2*η+η^2<δ*(1+δ)^3/4)
    (old:Bool×Q)(term:Sigma YA)(κ:I→ℝ)
    (G':letI : ∀j:Ix,ChartedSpace (NV j) (YA j):=Bk.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=NV) YA)
    (b c:ℕ→Ix→ℝ)(h:Ix→ℝ)(q₀:Q)(Tcore:ℝ)
    (S:∀n,C30RTod2ReadyActualPhase N Qe Bk L δ old term κ G' (b n) (c n) h q₀ Tcore)
    (raw:∀p∈H.outside,c30rOriginalF H p<1)
    (m cCmp:Ix→ℝ)(deep:∀i,m i<cCmp i)
    (price:C30RTod5ActualCofinalPhysicalAnnularPriceOnOneFixedParameterBand N Bk m δ)
    {φ:Ix→ℝ→ℝ}(cut:C30RTod5SamePhysicalCutRadius Bk.log cCmp φ)
    (high:∀i,IsClosed {q:Q|q∈(Bk.log i).source∧cCmp i≤(Bk.log i q).1})
    (sep:Pairwise (Disjoint on (fun i=>(Bk.log i).source)))
    (marks:∀i (y:YA i),(cCmp i,y)∈(Bk.log i).target ∧ (Bk.log i).symm (cCmp i,y)∈c30rTod2ReadyActualPhaseCut Bk cCmp)
    (early:∀ᶠ n in atTop,∀i,cCmp i<b n i):
    let K:=fun n=>c30rTod2ReadyActualPhaseCut Bk (c n)
    let d:=fun n=>(S n).X.radius∘(Subtype.val:K n→Q)
    let E:=fun n=>ActualFillingDouble (d n)
    let Cn:=fun n=>(S n).A.closedWrittenDoubleCover.repackNative L
    let x₀:=fun n=>actualFillingDoubleIncl (d n) true ⟨q₀,(S n).reference⟩
    letI(n:ℕ):ChartedSpace SM (E n):=(Cn n).sameChartedSpace (d n)
    letI(n:ℕ):IsManifold CutModel ∞ (E n):=(Cn n).sameDoubleIsManifold (d n)
    let Z:=fun n r (u:E n→ᵇℝ)=>C30RTod5ActualNormalizedSharpZero (S n).F (x₀ n) r u
    let Qout:=(Bk.log none).symm '' ({cCmp none}×ˢ(univ:Set (YA none)))
    (∀q∈Qout,(1/2:ℝ)≤c30rOriginalF H (N.product (0,q)).val)→
    (∀n,∀p,ContMDiffOn 𝓘(ℝ,SM) CutModel ∞ ((S n).A'.chart p).symm ((S n).A'.chart p).target)→
    (∀(r:ℕ→ℝ)(u:∀n,E n→ᵇℝ), (∀n,r n∈Icc δ (1:ℝ))→(∀n,Z n (r n) (u n))→
      ∀ᶠ n in atTop,∀q∈Qout,
        |c30rTod2NativePhysicalComparisonLapseOnActualStage N Qe (S n).A' (S n).F (S n).P (r n) (u n) ((S n).P q)-(1+r n)/2|≤η)→
    (∀i:I,∃M≥1,∀he:(∀n,∀p,ContMDiffOn 𝓘(ℝ,SM) CutModel ∞ ((S n).A'.chart p).symm ((S n).A'.chart p).target),
      ∀(r:ℕ→ℝ)(u:∀n,E n→ᵇℝ),(∀n,r n∈Icc δ (1:ℝ))→∀ (z:∀n,Z n (r n) (u n)),
      ∀ᶠ n in atTop,∀y:Y i,
        let q:=(Bk.log (some i)).symm (cCmp (some i),y)
        |c30rTod2NativePhysicalComparisonLapseOnActualStage N Qe (S n).A' (S n).F (S n).P (r n) (u n) ((S n).P q)|≤η ∧
          actualStageZeroAngle (S n).A' (S n).F (x₀ n) (r n) (u n) (z n) (he n) ((S n).P q)≤M)→
    ∀ᶠ n in atTop,∀r∈Icc δ (1:ℝ),∃u,Z n r u ∧
      ∀x∈(S n).P '' c30rTod2ReadyActualPhaseCut Bk cCmp,
        0<c30rTod5NativeSharpContactGap (S n).F (fun s x=>c30rTod2OriginalStationaryComparisonL N Qe s ((S n).P.symm x)) r u x:=by
  classical
  intro K d E Cn x₀
  letI(n:ℕ):ChartedSpace SM (E n):=(Cn n).sameChartedSpace (d n)
  letI(n:ℕ):IsManifold CutModel ∞ (E n):=(Cn n).sameDoubleIsManifold (d n)
  intro Z Qout time he out inn
  choose M Mp priceInner using inn
  let QI:∀i:I,Y i→Q:=fun i y=>(Bk.log (some i)).symm (cCmp (some i),y)
  let NI(n:ℕ)(r:ℝ)(u:E n→ᵇℝ)(p:Q):ℝ:=c30rTod2NativePhysicalComparisonLapseOnActualStage N Qe (S n).A' (S n).F (S n).P r u ((S n).P p)
  let good n r (u:E n→ᵇℝ):Prop:=
    (∀q∈Qout,|NI n r u q-(1+r)/2|≤η) ∧
      ∀z:Z n r u,∀i:I,∀y:Y i,|NI n r u (QI i y)|≤η ∧
        actualStageZeroAngle (S n).A' (S n).F (x₀ n) r u z (he n) ((S n).P (QI i y))≤M i
  have uniform:=c30rTod2_the_same_original_seeds_allow_one_uniform_late_cutoff_for_all_existing_normalized_roots_on_the_real_parameter_band
    (fun n=>E n→ᵇℝ) (Icc δ (1:ℝ)) ⟨dl.le,le_rfl⟩ Z good (fun n=>(S n).u₁) (fun n=>(S n).seed) (by
      intro r u rr z
      have ob:=out r u rr z
      have ib:=Filter.eventually_all.mpr (fun i=>priceInner i he r u rr z)
      filter_upwards [ob,ib] with n ob ib
      refine ⟨ob,?_⟩
      intro proof i y
      exact ib i y)
  filter_upwards [early,uniform] with n early goodN
  refine c30rTod2_the_same_phase_ready_double_pays_every_positive_root_on_its_genuine_earlier_comparison_cut
    N Qe Bk L δ η dp dl ηp ηsmall old term κ G' (b n) (c n) h q₀ Tcore (S n) raw m cCmp early deep price
    cut high sep marks time
    (fun r rr u z=> (goodN r rr u z).1)
    (fun i r rr u z y=>((goodN r rr u z).2 z i y).1) ?_
  intro _ i
  exact ⟨M i,Mp i, fun r rr u z y=>((goodN r rr u z).2 z i y).2⟩

end FinalPositiveBand
 

section FixedPhysicalPricesToGenuineEarlierCut
variable {I:Type*}[Fintype I][Fintype (Option I)]{Y:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
local notation "Ix" => Option I
local notation "YA" => C30RTod5SharpRimAngle Y
local notation "NV" => (C30RTod5SharpRimVectorModel (I:=I))

set_option maxHeartbeats 0 in
/-- Choose each comparison sphere in its original log chart, strictly
inside a later retained page. The prescribed compact is included before
any parameter root is chosen. The comparison radius is not an artificial
seam radius of the compactification. -/
theorem c30rTod2_the_true_original_sphere_prices_close_the_genuine_positive_band_on_any_prescribed_original_compact
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (Bk:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(L:(ℝ×Ω)≃L[ℝ]SM)
    (δ η:ℝ)(dp:0<δ)(dl:δ<1)(ηp:0<η)(ηsmall:2*η+η^2<δ*(1+δ)^3/4)
    (old:Bool×Q)(term:Sigma YA)(κ:I→ℝ)
    (G':letI : ∀j:Ix,ChartedSpace (NV j) (YA j):=Bk.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=NV) YA)
    (C:ActualGraphNativeLogClockCollars Q Ix)
    (rooms:∀i,(C.room i:Set Q)=(Bk.log i).source)(reads:∀i,C.depth i=fun q=>(Bk.log i q).1)
    (m:Ix→ℝ)(price:C30RTod5ActualCofinalPhysicalAnnularPriceOnOneFixedParameterBand N Bk m δ)
    (domains:C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C Bk m L)
    (h:Ix→ℝ)(q₀:Q)(Tcore:ℝ)(start:ℕ)(Kstar:Set Q)(Kc:IsCompact Kstar)
    (raw:∀p∈H.outside,c30rOriginalF H p<1):
    let b(n:ℕ)(i:Ix):ℝ:=max (C.start i) (max (Bk.base i) (m i))+(n:ℝ)+1
    let c(n:ℕ)(i:Ix):ℝ:=b n i+1+Real.log 8+1
    ∀(S:∀n,C30RTod2ReadyActualPhase N Qe Bk L δ old term κ G' (b (start+n)) (c (start+n)) h q₀ Tcore)
      (outerThreshold:ℝ)(ro:ℝ)(roP:0<ro),
    let rcut:=fun n=>c (start+n)
    let K:=fun n=>c30rTod2ReadyActualPhaseCut Bk (rcut n)
    let d:=fun n=>(S n).X.radius∘(Subtype.val:K n→Q)
    let E:=fun n=>ActualFillingDouble (d n)
    let Cn:=fun n=>(S n).A.closedWrittenDoubleCover.repackNative L
    let x₀:=fun n=>actualFillingDoubleIncl (d n) true ⟨q₀,(S n).reference⟩
    letI(n:ℕ):ChartedSpace SM (E n):=(Cn n).sameChartedSpace (d n)
    letI(n:ℕ):IsManifold CutModel ∞ (E n):=(Cn n).sameDoubleIsManifold (d n)
    let Z:=fun n r (u:E n→ᵇℝ)=>C30RTod5ActualNormalizedSharpZero (S n).F (x₀ n) r u
    (∀r>outerThreshold,∀q∈(Bk.log none).source,(Bk.log none q).1=r→
      (1/2:ℝ)≤c30rOriginalF H (N.product (0,q)).val)→
    (∀n,∀p,ContMDiffOn 𝓘(ℝ,SM) CutModel ∞ ((S n).A'.chart p).symm ((S n).A'.chart p).target)→
    (∀d>outerThreshold,ro<Real.exp d→
      ∀(r:ℕ→ℝ)(u:∀n,E n→ᵇℝ),(∀n,r n∈Icc δ (1:ℝ))→(∀n,Z n (r n) (u n))→
        ∀ᶠ n in atTop,∀q∈(Bk.log none).source,(Bk.log none q).1=d→
          |c30rTod2NativePhysicalComparisonLapseOnActualStage N Qe (S n).A' (S n).F (S n).P (r n) (u n) ((S n).P q)-(1+r n)/2|≤η)→
    (∀i:I,∃ri>0,∀ρ∈Ioo (0:ℝ) ri,∃M≥1,
      ∀he:∀n p,ContMDiffOn 𝓘(ℝ,SM) CutModel ∞ ((S n).A'.chart p).symm ((S n).A'.chart p).target,
      ∀(r:ℕ→ℝ)(u:∀n,E n→ᵇℝ),(∀n,r n∈Icc δ (1:ℝ))→∀ (z:∀n,Z n (r n) (u n)),
      ∀ᶠ n in atTop,∀p∈(Bk.log (some i)).source,(Bk.log (some i) p).1= -Real.log ρ→
        |c30rTod2NativePhysicalComparisonLapseOnActualStage N Qe (S n).A' (S n).F (S n).P (r n) (u n) ((S n).P p)|≤η ∧
          (0<actualFillingCenteredNativePressure (S n).A' ((S n).F.nativeSharp (r n)) 0 ((S n).P p)
              ((fun _=>0)∘((S n).A'.chart ((S n).P p)).symm)→
            actualStageZeroAngle (S n).A' (S n).F (x₀ n) (r n) (u n) (z n) (he n) ((S n).P p)≤M))→
    ∃(cCmp:Ix→ℝ)(φ:Ix→ℝ→ℝ)(_Xcmp:C30RTod5SamePhysicalCutRadius Bk.log cCmp φ),
      Kstar⊆c30rTod2ReadyActualPhaseCut Bk cCmp ∧ (∀i,m i<cCmp i) ∧
      (∀i (y:YA i),(cCmp i,y)∈(Bk.log i).target ∧
        (Bk.log i).symm (cCmp i,y)∈c30rTod2ReadyActualPhaseCut Bk cCmp) ∧
      ∀ᶠ n in atTop,(∀i,cCmp i<b (start+n) i) ∧
        (c30rTod2ReadyActualPhaseCut Bk cCmp⊆(S n).P.source) ∧
        ∀r∈Icc δ (1:ℝ),∃u,Z n r u ∧
          ∀x∈(S n).P '' c30rTod2ReadyActualPhaseCut Bk cCmp,
            0<c30rTod5NativeSharpContactGap (S n).F
              (fun s x=>c30rTod2OriginalStationaryComparisonL N Qe s ((S n).P.symm x)) r u x:=by
  classical
  intro b c S outerThreshold ro roP rcut K d E Cn x₀
  letI(n:ℕ):ChartedSpace SM (E n):=(Cn n).sameChartedSpace (d n)
  letI(n:ℕ):IsManifold CutModel ∞ (E n):=(Cn n).sameDoubleIsManifold (d n)
  intro Z fOuter he outerPrice innerPrice
  choose small smallP innerPay using innerPrice
  let floor:Ix→ℝ:=fun j=>j.elim outerThreshold (fun i=>m (some i))
  obtain ⟨j,ξ,Bcut,contains,depth,rfar,rinner,sep,high,marks,opened⟩:=
    c30rTod5_the_same_actual_comparison_core_meets_the_outer_radius_and_all_inner_radius_thresholds_before_selecting_its_late_filled_double
      C Bk rooms reads m L domains floor Kstar Kc ro roP small smallP
  let cCmp:=c j
  have ft:outerThreshold<cCmp none:=(depth none).2
  have dcmp(i:Ix):m i<cCmp i:=(depth i).1
  let Qout:=(Bk.log none).symm '' ({cCmp none}×ˢ(univ:Set (YA none)))
  have Fouter:∀q∈Qout,(1/2:ℝ)≤c30rOriginalF H (N.product (0,q)).val:=by
    rintro q ⟨⟨t,y⟩,⟨ht,_⟩,rfl⟩
    change t=cCmp none at ht
    subst t
    exact fOuter _ ft _ ((Bk.log none).map_target (marks none y).1) (congrArg Prod.fst (marks none y).2.2)
  have PaysOuter:∀(r:ℕ→ℝ)(u:∀n,E n→ᵇℝ),(∀n,r n∈Icc δ (1:ℝ))→(∀n,Z n (r n) (u n))→
    ∀ᶠ n in atTop,∀q∈Qout,
      |c30rTod2NativePhysicalComparisonLapseOnActualStage N Qe (S n).A' (S n).F (S n).P (r n) (u n) ((S n).P q)-(1+r n)/2|≤η:=by
    intro r u rr z
    filter_upwards [outerPrice (cCmp none) ft rfar r u rr z] with n paid
    rintro q ⟨⟨t,y⟩,⟨ht,_⟩,rfl⟩
    change t=cCmp none at ht
    subst t
    exact paid _ ((Bk.log none).map_target (marks none y).1) (congrArg Prod.fst (marks none y).2.2)
  have early:∀ᶠ n in atTop,∀i,cCmp i<b (start+n) i:=by
    obtain ⟨N₀,tail⟩:=eventually_atTop.mp opened
    filter_upwards [eventually_ge_atTop N₀] with n nn
    exact (tail (start+n) (nn.trans (Nat.le_add_left n start))).1
  have PaysInner:∀i:I,∃M≥1,
    ∀he:∀n p,ContMDiffOn 𝓘(ℝ,SM) CutModel ∞ ((S n).A'.chart p).symm ((S n).A'.chart p).target,
    ∀(r:ℕ→ℝ)(u:∀n,E n→ᵇℝ),(∀n,r n∈Icc δ (1:ℝ))→∀ (z:∀n,Z n (r n) (u n)),
    ∀ᶠ n in atTop,∀y:Y i,
      let q:=(Bk.log (some i)).symm (cCmp (some i),y)
      |c30rTod2NativePhysicalComparisonLapseOnActualStage N Qe (S n).A' (S n).F (S n).P (r n) (u n) ((S n).P q)|≤η ∧
      actualStageZeroAngle (S n).A' (S n).F (x₀ n) (r n) (u n) (z n) (he n) ((S n).P q)≤M:=by
    intro i
    let ρ:=Real.exp (-cCmp (some i))
    have radius:ρ∈Ioo (0:ℝ) (small i):=⟨Real.exp_pos _,rinner i⟩
    have eqρ:-Real.log ρ=cCmp (some i):=by rw [Real.log_exp,neg_neg]
    obtain ⟨M,Mp,paid⟩:=innerPay i ρ radius
    refine ⟨M,Mp,?_⟩
    intro he r u rr z
    filter_upwards [paid he r u rr z,early] with n paid en
    intro y
    let p:Q:=(Bk.log (some i)).symm (cCmp (some i),y)
    have py:p∈(Bk.log (some i)).source:=(Bk.log (some i)).map_target (marks (some i) y).1
    have pr:(Bk.log (some i) p).1= -Real.log ρ:=(congrArg Prod.fst (marks (some i) y).2.2).trans eqρ.symm
    obtain ⟨lp,angle⟩:=paid p py pr
    have pin:p∈(S n).P.source:=(S n).keep cCmp en (marks (some i) y).2.1
    have pd:((S n).P p).val.2.val=p:=by rw [((S n).incl p pin).1];rfl
    have zero:=native_zero_on_deep_retained_mark N Qe Bk (d n) (S n).A L (S n).R δ m price
      (S n).W old term raw (S n).A' (S n).F (S n).j (S n).frameTag (S n).readAll
      (r n) (rr n) ((S n).P p) (some i) (pd.symm ▸ py) (by rw [pd,pr,eqρ];exact (dcmp (some i)).le)
    exact ⟨lp,angle zero⟩
  have roots:=actual_cofinal_sphere_prices_imply_same_band_roots_after_one_late_index
    N Qe Bk L δ η dp dl ηp ηsmall old term κ G' (fun n=>b (start+n)) rcut h q₀ Tcore S raw m cCmp dcmp
    price Bcut high sep (fun i y=>⟨(marks i y).1,(marks i y).2.1⟩) early Fouter he PaysOuter PaysInner
  refine ⟨cCmp,ξ,Bcut,contains,dcmp,(fun i y=>⟨(marks i y).1,(marks i y).2.1⟩),?_⟩
  filter_upwards [early,roots] with n en root
  exact ⟨en,(S n).keep cCmp en,root⟩

end FixedPhysicalPricesToGenuineEarlierCut
 
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_original_harmonic_height_and_lapse_are_paid_on_the_same_real_phase_ready_stage
#print axioms EMClassification.Tod4.c30rTod2_the_true_original_sphere_prices_close_the_genuine_positive_band_on_any_prescribed_original_compact
#print axioms EMClassification.Tod4.c30rTod2_the_same_phase_stage_pays_the_true_positive_end_height_from_its_earlier_original_rim
