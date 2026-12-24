import C30RSeatSpin.OriginalPhysicalTheSameCofinalPhysicalDoubleAndEarlyActualCutContinueFromTheirNativeOneAngleAndLapseR3
import C30RSeatSpin.OriginalPhysicalTheSameTrueHarmonicComparisonSpherePaysItsAbsoluteAffineAngleFromItsOwnLapseAndTemporalSlotsR2
import C30RSeatSpin.OriginalPhysicalTheTwoIdenticalRealSpacetimeWritersProduceTheirOwnFullMetricCompatibleTransitionAndMeasuredGraphReader
import C30RSeatSpin.OriginalPhysicalTheMeasuredNativeNormalPaysTheAbsoluteRegisteredAngleOfTheSameTrueStationaryGraph
import C30RSeatSpin.OriginalPhysicalTheActualNormalizedPositiveZoomReadsAllOriginalTangentPairsAndPaysItsOwnRegularPhysicalFlightAtEveryMeasuredPointR2
import C30RTod6OnEachActualFixedPositiveSphereEveryOriginalMarkReceivesTheMeasuredMaterialClockOfItsOwnTrueNormalizedFillingRoot
import C30RSeatSpin.OriginalPhysicalTheActualFiniteMaterialNormalDefinedByItsOwnPositivePressurePaysAllItsTrueComparisonAngleInputs
import C30RTod5EveryAdmittedCofinalExtremeCompactZeroPaysItsWholeOriginalSphereFromItsOwnTrueFixedAlphaRoofR3
import C30RTod6TheTwoGenuinePositivePhysicalAnnuliGiveTheExactNativeLapseOfEveryLateRootInTheSameAmbientModuleAsItsActualComparisonClock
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
local instance c30rTod2PositiveBandOriginalOrbitChart : ChartedSpace SM Q := H.actualOrbitChartedSpace
local instance c30rTod2PositiveBandOriginalOrbitManifold : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold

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
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

section LocalPayments
variable {D:Type*}[TopologicalSpace D][T2Space D][SecondCountableTopology D]
  [ChartedSpace SM D][IsManifold CutModel ∞ D][CompactSpace D][PreconnectedSpace D]
  [MeasurableSpace D][BorelSpace D][Nonempty D]

set_option maxHeartbeats 0 in
private theorem literal_material_clock_angle_on_native_stage
    (N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A)
    (P:OpenPartialHomeomorph Q D)(r:ℝ)(u:D→ℝ)
    (UC:∀b,ContDiffOn ℝ 2 (u∘(A.chart b).symm) (A.chart b).target)
    (ad:(F.nativeSharp r).pressureAdmissible 0 u)
    (p:Q)(pp:p∈P.source)(q:ST→Q)(w:SM→ℝ)(x:SM)(wd:DifferentiableAt ℝ w x)
    (σ ε m:ℝ)(sig:σ^2=1)(ep:0<ε)(g:Cov2)(scale:ℝ)(scalePos:0<scale)
    (reg:∀v∈P.source,v∈(extChartAt CutModel p).source→
      P v∈(A.chart (P p)).source ∧ A.chart (P p) (P v)=extChartAt CutModel p v ∧
      ∀ t:ℝ,(F.nativeSharp r).metricAt 0 (P p) (actualAxisRepack.symm (t,extChartAt CutModel p v))=
        c30rGSharpFromOriginal N₀ Qe p r (actualAxisRepack.symm (t,extChartAt CutModel p v))) :
    let α := (axisRead 0:ST→L[ℝ]ℝ)
    let time := fun z:ST=>σ*(α z/ε)
    let Y := fun z:ST=>(N₀.product (time z,q z)).val
    let K := restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe r)
    let j := actualGraphTiltedRepackImmersion w
    let z := j x
    q z=p →
    ContMDiffAt NativeSpaceTimeModel CutModel 1 q z →
    (∀ᶠ y in 𝓝 x,time (j y)=u (P (q (j y)))) →
    (∀v b,chartB g z v b=scale^2*chartB K z v b) →
    IsUnit (g z).det → (g z).transpose=g z →
    0<actualFillingCenteredNativePressure A (F.nativeSharp r) 0 (P p) ((fun _=>0)∘(A.chart (P p)).symm) →
    ∀ n:ST,chartB g z n n= -1 → (∀v,chartB g z n (fderiv ℝ j x v)=0) →
      |chartB g z n (graphActualTemporalObserver g α z)|≤m →
      |((F.nativeSharp r).registerSameHeight 0 u UC ad).writtenFixedComparisonAngle
        (fun _=>0) (P p) (A.chart (P p) (P p))|≤m := by
  intro α time Y K j z mark qc roof units det sym zero n nu no obs
  let e := extChartAt CutModel p
  let b := P p
  let y := A.chart b b
  let h := u∘(A.chart b).symm
  let k := actualGraphTiltedRepackImmersion h
  let G := (F.nativeSharp r).metricAt 0 b
  let f := fun v:ST=>actualAxisRepack.symm (time v,e (q v))
  let d := fun v:SM=>e (q (j v))
  let β := fun v:ST=>σ*α v
  have ps : p∈e.source := mem_extChartAt_source p
  have qS : q z∈e.source := mark.symm ▸ ps
  have known := reg p pp ps
  have yP : y=e p := known.2.1
  have dy : d x=y := by change e (q z)=y; rw [mark,yP]
  have Yt : y∈(A.chart b).target := (A.chart b).map_source (A.memSource b)
  have yd : DifferentiableAt ℝ h y :=
    ((UC b).contDiffAt ((A.chart b).open_target.mem_nhds Yt)).differentiableAt (by simp)
  have jd : DifferentiableAt ℝ j x := by
    change DifferentiableAt ℝ (fun v=>actualAxisRepack.symm (w v,v)) x
    exact actualAxisRepack.symm.differentiableAt.comp x (wd.prodMk differentiableAt_id)
  have kd : DifferentiableAt ℝ k (d x) := by
    rw [dy]
    change DifferentiableAt ℝ (fun v=>actualAxisRepack.symm (h v,v)) y
    exact actualAxisRepack.symm.differentiableAt.comp y (yd.prodMk differentiableAt_id)
  have ec : ContMDiffAt CutModel 𝓘(ℝ,SM) 1 e (q z) :=
    contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using qS)
  have fdS : DifferentiableAt ℝ (e∘q) z :=
    (contMDiffAt_iff_contDiffAt.mp (ec.comp z qc)).differentiableAt (by simp)
  have dd : DifferentiableAt ℝ d x := by
    let g : ST→SM := fun a=>e (q a)
    have gd : DifferentiableAt ℝ g (j x) := fdS
    have hd : DifferentiableAt ℝ (g∘j) x := gd.comp x jd
    exact hd
  have td : DifferentiableAt ℝ time z := by
    let c : ST→L[ℝ]ℝ := (σ/ε) • α
    have eq : time = (c : ST→ℝ) := by
      funext a
      simp only [time,c,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    rw [eq]
    exact c.differentiableAt
  have fd : DifferentiableAt ℝ f z := actualAxisRepack.symm.differentiableAt.comp z (td.prodMk fdS)
  obtain ⟨O,Osub,Oo,zO⟩ := _root_.mem_nhds_iff.mp
    (qc.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds qS))
  have event : EqOn (c30rSourceRoom N₀ p∘f) Y O := by
    intro v vO
    change (N₀.product ((actualAxisRepack (f v)).1,e.symm (actualAxisRepack (f v)).2)).val=_
    dsimp only [f]
    rw [ContinuousLinearEquiv.apply_symm_apply,e.left_inv (Osub vO)]
  have fz : f z=actualAxisRepack.symm (time z,e p) := by change actualAxisRepack.symm (time z,e (q z))=_;rw [mark]
  have fs : c30rInsideSource H p (f z) := by
    change (actualAxisRepack (f z)).2∈e.target
    rw [fz,ContinuousLinearEquiv.apply_symm_apply]
    exact e.map_source ps
  have rd : MDifferentiableAt STModel STModel (c30rSourceRoom N₀ p) (f z) :=
    (c30rSourceRoomSmooth N₀ p (f z) fs).mdifferentiableAt (by simp)
  let acceptable : Set ST := q ⁻¹' (e.source ∩ P.source)
  have qP : q z∈P.source := by rw [mark]; exact pp
  have eo : IsOpen e.source := isOpen_extChartAt_source p
  have receive : e.source∩P.source∈𝓝 (q z) :=
    (eo.inter P.open_source).mem_nhds ⟨qS,qP⟩
  have acc : acceptable∈𝓝 z := qc.continuousAt.preimage_mem_nhds receive
  have accj : j ⁻¹' acceptable∈𝓝 x := jd.continuousAt.preimage_mem_nhds acc
  obtain ⟨SM₀,Vsub,Vo,xV⟩ := _root_.mem_nhds_iff.mp (inter_mem accj roof)
  have graph : EqOn (f∘j) (k∘d) SM₀ := by
    intro v vV
    have ve : q (j v)∈e.source := (Vsub vV).1.1
    have vp : q (j v)∈P.source := (Vsub vV).1.2
    obtain ⟨S₀,S₁,_⟩:=reg _ vp ve
    have hv : h (d v)=u (P (q (j v))) := by
      change u ((A.chart b).symm (e (q (j v))))=_
      rw [←S₁,(A.chart b).left_inv S₀]
    change actualAxisRepack.symm (time (j v),e (q (j v)))=actualAxisRepack.symm (h (d v),d v)
    exact congrArg actualAxisRepack.symm (Prod.ext ((Vsub vV).2.trans hv.symm) rfl)
  have nativePoint : f z=k y := (graph xV).trans (congrArg k dy)
  have pull (v w:ST) : chartB K z v w=c30rGlobalSharpTensor Qe r (Y z)
      (mfderiv STModel STModel Y z v) (mfderiv STModel STModel Y z w) :=
    actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings
      (c30rGlobalSharpTensor Qe r) Y z v w
  have inj : Function.Injective (mfderiv STModel STModel Y z) := by
    change Function.Injective (fun v:ST=>mfderiv STModel STModel Y z v)
    intro v w eq
    change mfderiv STModel STModel Y z v=mfderiv STModel STModel Y z w at eq
    apply rest_mass_actual_written_metric_right_slot_nondegenerate g z v w det
    intro a
    rw [units a v,units a w,pull a v,pull a w,eq]
  obtain ⟨J,Jd,flight⟩:=
    c30rTod2_the_same_actual_spacetime_events_and_the_true_material_derivative_pay_their_whole_coordinate_transition
      Y (c30rSourceRoom N₀ p) f O Oo z zO event fd rd inj
  have nativeMetric : G (f z)=c30rGSharpFromOriginal N₀ Qe p r (f z) := by
    rw [fz]; exact known.2.2 (time z)
  have newPair (v w:ST) : chartB G (f z) v w=c30rGlobalSharpTensor Qe r (c30rSourceRoom N₀ p (f z))
      (mfderiv STModel STModel (c30rSourceRoom N₀ p) (f z) v)
      (mfderiv STModel STModel (c30rSourceRoom N₀ p) (f z) w) := by
    rw [chartB_eval,nativeMetric,←chartB_eval]
    exact c30rTrueSharpChartAllTangentRead N₀ Qe p r (f z) fs v w
  have samePair (v w:ST) : chartB K z v w=chartB G (f z) (J v) (J w) := by
    rw [pull,newPair,flight,flight]
    have a : c30rSourceRoom N₀ p (f z)=Y z := event zO
    rw [a]
  let Jg:=J.trans (c30rTod2LiteralPositiveReadUnit ST scale scalePos.ne')
  have JgRead(v:ST):Jg v=scale • J v:=rfl
  have physicalPair(v w:ST):chartB g z v w=chartB G (f z) (Jg v) (Jg w):=by
    rw [units v w,samePair v w,JgRead v,JgRead w]
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    ring
  let zeroH : D→ℝ := fun _=>0
  have zeroClock : c30rTod5TrueComparisonClock (zeroH∘(A.chart b).symm) 0=(α:ST→ℝ) := by
    funext v; simp [c30rTod5TrueComparisonClock,zeroH,α]
  have matrix : G (f z)=F.G r b y := by
    rw [fz,←yP]
    change (F.nativeSharp r).metricAt 0 b (actualAxisRepack.symm (time z,y))=_
    have met : G (actualAxisRepack.symm (time z,y))=G (actualFillingNativeADMRead b y) := by
      simp only [G,ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
    exact met.trans (F.nativeSharpReadsAllOriginalMetricSlots r 0 b y)
  have nd : IsUnit (G (f z)).det := isUnit_iff_ne_zero.mpr (matrix.symm ▸ (F.negative r b y Yt).ne)
  have pα : 0<graphActualClockSquare G α (f z) := by
    have e₁ := c30rTod5_the_fixed_comparison_clocks_actual_pressure_is_the_same_centered_native_pressure_at_every_height_and_every_chart
      A (F.nativeSharp r) 0 zeroH (fun _=>contDiffOn_const) b y Yt 0 (time z)
    rw [zeroClock,(A.chart b).left_inv (A.memSource b)] at e₁
    rw [fz,←yP,e₁]
    exact zero
  obtain ⟨sq,_,sameAbs⟩ :=
    c30rTod2_the_true_unit_time_hand_of_the_original_clock_changes_only_the_sign_of_its_observer_and_not_the_actual_measured_angle
      G α (f z) (Jg n) σ α.differentiableAt sig
  have pβ:0<graphActualClockSquare G β (f z):=sq.symm ▸ pα
  have plain : (β∘f)=(fun v:ST=>ε⁻¹*α v) := by
    funext v
    have s : α (f v)=time v := (c30rLead14_actualAxisRepack_symm_reads_all_slots (time v,e (q v))).1
    change σ*α (f v)=_
    rw [s]
    change σ*(σ*(α v/ε))=_
    rw [←mul_assoc,←pow_two,sig,one_mul,div_eq_mul_inv,mul_comm]
  have clock (v:ST) : fderiv ℝ β (f z) (J v)=ε⁻¹*fderiv ℝ α z v := by
    have left:=(((α.hasFDerivAt.const_mul σ).differentiableAt : DifferentiableAt ℝ β (f z)).hasFDerivAt.comp z Jd).fderiv
    have right:HasFDerivAt (fun v:ST=>ε⁻¹*α v) (ε⁻¹ • α) z:=α.hasFDerivAt.const_mul _
    have e:=congrArg (fun g:ST→ℝ=>fderiv ℝ g z) plain
    rw [left,right.fderiv] at e
    have eq := congrArg (fun A : ST→L[ℝ]ℝ=>A v) e
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,ContinuousLinearMap.smul_apply,
      smul_eq_mul,α.fderiv] using eq
  have clockg(v:ST):fderiv ℝ β (f z) (Jg v)=(scale*ε⁻¹)*fderiv ℝ α z v:=by
    rw [JgRead,map_smul,smul_eq_mul,clock]
    ring
  have backClock(v:ST):fderiv ℝ α z (Jg.symm v)=(ε/scale)*fderiv ℝ β (f z) v:=by
    have e:=clockg (Jg.symm v)
    rw [Jg.apply_symm_apply] at e
    rw [e]
    field_simp [scalePos.ne',ep.ne'] <;> ring
  have back(v w:ST):chartB G (f z) v w=chartB g z (Jg.symm v) (Jg.symm w):=by
    rw [physicalPair,Jg.apply_symm_apply,Jg.apply_symm_apply]
  obtain ⟨_,_,angles⟩:=
    c30rTod5_the_same_physical_comparison_clock_supplies_its_positive_regular_dual_square_and_measured_angle_without_a_second_temporality_assumption
      G g β α (f z) z Jg.symm (ε/scale) (div_pos ep scalePos) nd det sym pβ back backClock
  have ppair : |chartB G (f z) (Jg n) (graphActualTemporalObserver G α (f z))|≤m := by
    have r₀:=angles (Jg n)
    rw [Jg.symm_apply_apply] at r₀
    have absEq:=congrArg abs r₀
    rw [abs_neg,abs_neg] at absEq
    exact (sameAbs.symm.trans absEq).trans_le obs
  obtain ⟨I,Id⟩:=
    c30rTod2_the_actual_invertible_four_dimensional_overlap_and_one_true_graph_make_the_literal_spatial_derivative_an_equivalence
      f d w k SM₀ Vo x xV J Jd dd wd kd graph
  have graphEq : (f∘j)=ᶠ[𝓝 x](k∘d) := (Vo.eventually_mem xV).mono (fun _ hv=>graph hv)
  have tangent (v:SM) : J (fderiv ℝ j x v)=fderiv ℝ k y (I v) := by
    have e := congrArg (fun N₀ : SM→L[ℝ]ST=>N₀ v)
      ((Jd.comp x jd.hasFDerivAt).fderiv.symm.trans
        (graphEq.fderiv_eq.trans (kd.hasFDerivAt.comp x Id).fderiv))
    have line : J (fderiv ℝ j x v)=fderiv ℝ k (d x) (I v) := e
    exact dy ▸ line
  have nunit : chartB G (f z) (Jg n) (Jg n)= -1 := (physicalPair n n).symm.trans nu
  have north (v:SM) : chartB G (f z) (Jg n) (fderiv ℝ k y v)=0 := by
    obtain ⟨a,rfl⟩:=I.surjective v
    have v₀:= (physicalPair n (fderiv ℝ j x a)).symm.trans (no a)
    rw [JgRead (fderiv ℝ j x a),tangent a,map_smul,smul_eq_mul] at v₀
    exact (mul_eq_zero.mp v₀).resolve_left scalePos.ne'
  rw [nativePoint] at pα nunit north ppair
  have exactAngle :=
    c30rTod2_a_true_native_unit_normal_to_the_same_graph_measures_exactly_the_absolute_registered_affine_angle
      A F r u UC ad b pα (Jg n) nunit north
  exact exactAngle.trans_le ppair


private def nativeLapseAt
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A)
    (P:OpenPartialHomeomorph Q D)(s:ℝ)(u:D→ℝ)(x:D):ℝ :=
  (c30rTod2OriginalStationaryComparisonL N Qe s (P.symm x))^((1:ℝ)/3) /
    Real.sqrt (actualFillingCenteredNativePressure A (F.nativeSharp s) 0 x (u∘(A.chart x).symm))

def C30RTod2ExtremeNativeAngleDataAtOriginalMark
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (P:OpenPartialHomeomorph Q D)(s:ℝ)(u:D→ℝ)
    (e:OpenPartialHomeomorph Q (ℝ×C))(rot:StationaryFlow C)(Φ:C×ℝ→C)
    (σ ε:ℝ)(h:ℝ×C→ℝ)(p:Q)(i:C)(x:SM)(m:ℝ):Prop :=
  let a:=chartAt Ω i
  let f:=c30rTod5CanonicalTravelSlots
  let w:=fun x:SM=>ε*h (-Real.log (ε*x 0),a.symm (x 1,x 2))
  let time:=fun z:ST=>σ*((f z).1/ε)
  let q:=fun z:ST=>e.symm (-Real.log (ε*(f z).2.1),
    rot.eval (-((f z).1/ε)) (Φ (a.symm (f z).2.2,-((f z).2.1*(f z).1))))
  let Y:=fun z:ST=>(N.product (time z,q z)).val
  let K:=restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe s)
  let j:=actualGraphTiltedRepackImmersion w
  let z:=j x
  let n:=stationaryGraphNormalCoord K (actualGraphVerticalPhysicalSlope w) z
  q z=p ∧ ContDiffAt ℝ ∞ w x ∧ ContMDiffAt NativeSpaceTimeModel CutModel ∞ q z ∧
    (∀ᶠ y in 𝓝 x,time (j y)=u (P (q (j y)))) ∧ IsUnit (K z).det ∧ (K z).transpose=K z ∧
    chartB K z n n= -1 ∧ (∀v,chartB K z n (fderiv ℝ j x v)=0) ∧
    |chartB K z n (graphActualTemporalObserver K (axisRead 0) z)|≤m

/-- The extreme end supplies the normalized material observer of this
one roof. The affine angle following from it is the original native
comparison angle of that very solution, not an additional price. -/
theorem c30rTod2_the_same_physical_fixed_alpha_angular_measurement_pays_its_true_native_absolute_affine_angle
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A)
    (P:OpenPartialHomeomorph Q D)(s:ℝ)(u:D→ℝ)
    (uc:∀p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (ad:(F.nativeSharp s).pressureAdmissible 0 u)
    (p:Q)(pp:p∈P.source)
    (e:OpenPartialHomeomorph Q (ℝ×C))(rot:StationaryFlow C)(Φ:C×ℝ→C)
    (σ ε:ℝ)(sig:σ^2=1)(ep:0<ε)(h:ℝ×C→ℝ)(i:C)(x:SM)(m:ℝ)
    (reg:∀v∈P.source,v∈(extChartAt CutModel p).source→
      P v∈(A.chart (P p)).source ∧ A.chart (P p) (P v)=extChartAt CutModel p v ∧
      ∀t:ℝ,(F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,extChartAt CutModel p v))=
        c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,extChartAt CutModel p v)))
    (zero:0<actualFillingCenteredNativePressure A (F.nativeSharp s) 0 (P p) ((fun _=>0)∘(A.chart (P p)).symm))
    (data:C30RTod2ExtremeNativeAngleDataAtOriginalMark N Qe P s u e rot Φ σ ε h p i x m):
    |((F.nativeSharp s).registerSameHeight 0 u uc ad).writtenFixedComparisonAngle
        (fun _=>0) (P p) (A.chart (P p) (P p))|≤m :=by
  let a:=chartAt Ω i
  let f:=c30rTod5CanonicalTravelSlots
  let w:=fun x:SM=>ε*h (-Real.log (ε*x 0),a.symm (x 1,x 2))
  let q:=fun z:ST=>e.symm (-Real.log (ε*(f z).2.1),
    rot.eval (-((f z).1/ε)) (Φ (a.symm (f z).2.2,-((f z).2.1*(f z).1))))
  obtain ⟨qz,wc,qc,roof,det,sym,one,orth,angle⟩:=data
  let K:Cov2:=restMassActualNativeSpacetimeTensorPull (fun z:ST=>(N.product (σ*((f z).1/ε),q z)).val)
    (c30rGlobalSharpTensor Qe s)
  exact literal_material_clock_angle_on_native_stage
    N Qe A F P s u uc ad p pp q w x (wc.differentiableAt (by simp)) σ ε m sig ep K 1 one_pos reg
    qz (qc.of_le (by simp)) roof (fun _ _=>by simp only [one_pow,one_mul] <;> rfl) det sym zero _ one orth angle

set_option maxHeartbeats 0 in

/-- The normalized finite material tensor reads exactly the same
stationary quotient and graph germ as the continuum problem. Its
constant zoom factor is handled inside the material clock reader,
so no separately transported normal or four-dimensional frame is
needed on the native page. -/
private theorem finite_price_on_same_native_mark
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A)
    (P:OpenPartialHomeomorph Q D)(s:ℝ)(u:D→ℝ)
    (uc:∀p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (ad:(F.nativeSharp s).pressureAdmissible 0 u)(p:Q)(pp:p∈P.source)
    (reg:∀q∈P.source,q∈(extChartAt CutModel p).source→
      P q∈(A.chart (P p)).source ∧ A.chart (P p) (P q)=extChartAt CutModel p q ∧
      ∀t:ℝ,(F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,extChartAt CutModel p q))=
        c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,extChartAt CutModel p q)))
    (zero:0<actualFillingCenteredNativePressure A (F.nativeSharp s) 0 (P p) ((fun _=>0)∘(A.chart (P p)).symm))
    (X:ST→M)(b:SM×ℝ→Q)(h:SM→ℝ)(σ μ ν κ ε:ℝ)(sig:σ^2=1)(ep:0<ε)(θ:Ω)
    (O:Opens ST)(U:Opens SM)(x:SM)(xU:x∈U):
    let f:=fun z:ST=>c30rTod5LiftArmScreen θ+ε • actualTwoRatioRindlerShape μ ν κ z
    let Xe:=X∘f
    let G:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe s) μ ν κ ε θ
    let j:=actualGraphTiltedRepackImmersion h
    let z:=j x
    let n:=stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h) z
    z∈O →
    ContDiffAt ℝ 1 h x →
    ContMDiffAt 𝓘(ℝ,SM×ℝ) CutModel 1 b (x,h x) →
    b (x,h x)=p →
    (∀a∈O,let t:=actualAxisRepack a;(N.product (σ*t.1,b (t.2,t.1))).val=Xe a) →
    (∀v∈U,b (v,h v)∈P.source ∧ σ*h v=u (P (b (v,h v)))) →
    IsUnit (G z).det → (G z).transpose=G z →
    (∃L:ST≃L[ℝ]ST,∀x y,chartB G z x y=graphMinkowskiPair (L x) (L y)) →
    G z 0 0<0 → (G z)⁻¹ 0 0<0 →
    0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope h) z →
    ∀m:ℝ,-chartB G z n (graphActualTemporalObserver G (axisRead 0) z)≤m →
    |((F.nativeSharp s).registerSameHeight 0 u uc ad).writtenFixedComparisonAngle
      (fun _=>0) (P p) (A.chart (P p) (P p))|≤m:=by
  intro f Xe G j z n zO hs bs mark flight roof det sym Lor time cov pressure m angle
  let a : ST→ℝ := axisRead 0
  let q : ST→Q := fun v=>b ((actualAxisRepack v).2,(actualAxisRepack v).1)
  let t : ST→ℝ := fun v=>σ*(a v/1)
  let Y : ST→M := fun v=>(N.product (t v,q v)).val
  let K:Cov2:=restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe s)
  have aRead(v:ST):a v=(actualAxisRepack v).1:=by
    have R:=(c30rLead14_actualAxisRepack_symm_reads_all_slots (actualAxisRepack v)).1
    rw [ContinuousLinearEquiv.symm_apply_apply] at R
    exact R
  have im(v:SM):actualAxisRepack (j v)=(h v,v):=actualAxisRepack.apply_symm_apply _
  have qz:q z=p:=by change b ((actualAxisRepack (j x)).2,(actualAxisRepack (j x)).1)=p;rw [im];exact mark
  have qc:ContMDiffAt NativeSpaceTimeModel CutModel 1 q z:=by
    have e:ContDiff ℝ 1 (fun v:ST=>((actualAxisRepack v).2,(actualAxisRepack v).1)):=
      actualAxisRepack.contDiff.snd.prodMk actualAxisRepack.contDiff.fst
    have b₀:ContMDiffAt 𝓘(ℝ,SM×ℝ) CutModel 1 b ((actualAxisRepack z).2,(actualAxisRepack z).1):=by
      simpa only [z,im x] using bs
    exact b₀.comp z (contMDiffAt_iff_contDiffAt.mpr e.contDiffAt)
  have rg:∀ᶠ v in 𝓝 x,t (j v)=u (P (q (j v))) := by
    filter_upwards [U.isOpen.eventually_mem xU] with v hv
    change σ*(a (j v)/1)=u (P (b ((actualAxisRepack (j v)).2,(actualAxisRepack (j v)).1)))
    rw [aRead,im,div_one]
    exact (roof v hv).2
  have same:EqOn Y Xe O:=by
    intro v vo
    change (N.product (σ*(a v/1),q v)).val=Xe v
    rw [aRead,div_one]
    exact flight v vo
  have eY:Y=ᶠ[𝓝 z] Xe:=(O.isOpen.eventually_mem zO).mono (fun _ vO=>same vO)
  have dY:=eY.mfderiv_eq (I:=STModel) (I':=STModel)
  obtain ⟨_,_,pull⟩:=
    c30rTod2_the_same_true_normalized_positive_physical_zoom_reads_all_original_tensor_pairs_and_supplies_its_actual_full_rank_spacetime_flight
      (c30rGlobalSharpTensor Qe s) X μ ν κ ε θ z det
  have pairs(v w:ST):chartB G z v w=(ε⁻¹)^2*chartB K z v w:=by
    rw [pull v w]
    have KK:=actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings
      (c30rGlobalSharpTensor Qe s) Y z v w
    rw [KK,dY,same zO]
    rfl
  obtain ⟨_,un,orth,positive⟩:=
    c30rTod2_the_actual_canonical_material_meridian_normal_and_its_strict_time_entries_pay_every_positive_measured_angle_input_on_the_same_true_roof
      G h x m (hs.differentiableAt (by simp)) det sym Lor time cov pressure angle
  have absolute : |chartB G z n (graphActualTemporalObserver G (axisRead 0) z)|≤m := by
    rw [abs_of_nonpos (neg_pos.mp positive.1).le]
    exact positive.2
  exact literal_material_clock_angle_on_native_stage
    N Qe A F P s u uc ad p pp q h x (hs.differentiableAt (by simp)) σ 1 m sig one_pos G ε⁻¹ (inv_pos.mpr ep) reg
    qz qc rg pairs det sym zero n un orth absolute
end LocalPayments

section SameTruePositiveMaterialSphere
variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
variable {Iₚ:Type*}[Fintype Iₚ]{Yₚ:Iₚ→Type*}[∀i,TopologicalSpace (Yₚ i)]

variable {T:Type*}[TopologicalSpace T][CompactSpace T]
set_option maxHeartbeats 0 in
theorem c30rTod2_the_same_positive_material_meridian_pays_its_one_original_native_absolute_affine_angle
 (J:Type*)(N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Yₚ i))(i:Iₚ)(mark:Yₚ i≃ₜT)(θ:T→OpenPartialHomeomorph T Ω)
 (Xw:T→ST→M)(near:T→Set T)(eligible:∀a,near a⊆(θ a).source)(act:StationaryFlow (Yₚ i))
 (κ μ η B b₀ σ:ℝ)(sig:σ^2=1)(cuts:ℕ→ℝ)
 (receipt:C30RTod6TheTrueWholePositiveRimMeasuresItsOwnActualRegisteredNativeRootAndMaterialClockOnACommonFiniteCover J N Qe e i mark θ Xw near act κ μ η B b₀ σ cuts):
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 ∃m≥1,∃δ>0,∀ε∈Ioc (0:ℝ) δ,∃N₀:ℕ,∀n≥N₀,
 ∀(b c:Iₚ→ℝ)(outer:Iₚ→Bool)(φ:Iₚ→ℝ→ℝ),
 b i=cuts n → (∀k,b k+1+Real.log 8<c k)→(∀k,StrictAnti (φ k))→(∀k,φ k (b k)=1)→
 ∀(X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SM)
   (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q J Ω)
   (R:C30RTod5ActualSameTruncationShellRoster A L Iₚ)(band:Set ℝ)
   (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
   (old:Bool×Q)(terminal:J)(base:c30rTod5SameOriginalCut e c),
   (∀k,R.side k=Subtype.val ⁻¹' (e k).source)→
   (∀k,let g:=(c30rTod5PhysicalDepthGap (outer k) (c k) (b k))⁻¹
       let eps:=c30rTod5OriginalRatioScale (outer k) (c k)
       R.hi k=g*(if outer k then 2*eps else 3*eps/4))→
   let K:=c30rTod5SameOriginalCut e c
   let d:=X.radius∘(Subtype.val:K→Q)
   let D:=ActualFillingDouble d
   let C:=A.closedWrittenDoubleCover.repackNative L
   letI:=C.sameChartedSpace d
   letI:=C.sameDoubleIsManifold d
   let Z:=W.actualWholePhysicalFill old terminal
   ∀[T2Space D][PreconnectedSpace D][MeasurableSpace D][BorelSpace D][Nonempty D]
     [SecondCountableTopology D][CompactSpace D]
     (A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')
     (j:D→C30RTod5SignedFillIndex H J),
     (∀x,A'.chart x=C.chart (j x))→(∀p:K,0<d p→j (actualFillingDoubleIncl d true p)=.inl (true,p.val))→
     (∀s∈band,∀x y,F.G s x y=Z.actualTensor s (j x) y)→
     ∀(he : ∀p,ContMDiffOn 𝓘(ℝ,SM) CutModel ∞ (A'.chart p).symm (A'.chart p).target),
     ∀(s:ℝ),s∈band→s∈Icc (0:ℝ) 1→∀(ref:D)(u:D→ᵇℝ),
     ∀(U₀:C30RTod5ActualNormalizedSharpZero F ref s u),
     (∀p y,y∈(A'.chart p).target→∃L':ST≃L[ℝ]ST,∀v w,actualFillingPair4 (F.G s p y) v w=graphMinkowskiPair (L' v) (L' w))→
     (∀v:D,v.val.2.val∈(e i).source ∧ b₀≤(e i v.val.2.val).1→|u v|≤B)→

     (∀w:Yₚ i,∀hit:(e i).symm (-Real.log ε,w)∈K,
       let x:=actualFillingDoubleIncl d true ⟨(e i).symm (-Real.log ε,w),hit⟩
       0<actualFillingCenteredNativePressure A' (F.nativeSharp s) 0 x ((fun _=>0)∘(A'.chart x).symm))→

     ∀w:Yₚ i,let q₀:Q:=(e i).symm (-Real.log ε,w)
     ∃hit:q₀∈K,let node:=actualFillingDoubleIncl d true ⟨q₀,hit⟩
     let uc (p:D) : ContDiffOn ℝ 2 (u∘(A'.chart p).symm) (A'.chart p).target :=
       (contMDiffOn_iff_contDiffOn.mp (U₀.1.comp_contMDiffOn (he p))).of_le
         (show (2:ℕ∞ω)≤∞ by simp)
     |((F.nativeSharp s).registerSameHeight 0 u uc U₀.2.2.1).writtenFixedComparisonAngle
       (fun _=>0) node (A'.chart node node)|≤m := by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 obtain ⟨m,mp,Pg,δ,δp,ready⟩ :=
   c30rTod6_every_original_zero_time_mark_of_the_actual_positive_sphere_receives_its_own_co_rotating_material_clock_and_its_whole_native_filling_flight
     J N Qe e i mark θ Xw near eligible act κ μ η B b₀ σ sig cuts receipt
 refine ⟨m,mp,δ,δp,?_⟩
 intro ε ep
 obtain ⟨n₀,n₀pay⟩ := ready ε ep
 refine ⟨n₀,?_⟩
 intro n nn b c outer φ bc late anti one X L A R band W old terminal base side scale K d D C Z
 letI : ChartedSpace SM D := C.sameChartedSpace d
 letI : IsManifold CutModel ∞ D := C.sameDoubleIsManifold d
 intro t2 connected ms bor nh sc cp A' F idx same tag fields he s S S' ref u U₀ lor bound strict w q₀
 let uc (p:D) : ContDiffOn ℝ 2 (u∘(A'.chart p).symm) (A'.chart p).target :=
   (contMDiffOn_iff_contDiffOn.mp (U₀.1.comp_contMDiffOn (he p))).of_le (show (2:ℕ∞ω)≤∞ by simp)
 obtain ⟨hit,a,aPg,P,U,O,xcU,zO,good,pP,pnode,hm,markQ,full,hs,roof,reg,flight,det,sym,frame,bt,ct,pressure,un,maximal,obs⟩ :=
   n₀pay n nn b c outer φ bc late anti one X L A R band W old terminal base side scale
     A' F idx same tag fields s S S' ref u U₀ lor bound w
 let node := actualFillingDoubleIncl d true ⟨q₀,hit⟩
 let atTime := u node/σ
 let turned := act.eval atTime w
 let k := mark.toOpenPartialHomeomorph.trans (θ a)
 let y := k turned
 let q := fun (v:SM×ℝ)=>(e i).symm
   (-Real.log (ε*v.1 0),act.eval (-v.2) (k.symm (y+ε • (v.1 1,v.1 2))))
 let h : SM→ℝ := c30rTod6LiteralCorotatingRoofOfAnActualUnchangedPositivePage K
   (actualFillingDoubleIncl d true) (fun v=>u v) σ q
 let xc : SM := WithLp.toLp 2 (fun v:Ix3=>if v=0 then 1 else 0)
 let jh := actualGraphTiltedRepackImmersion h
 let g := c30rTod6OriginalPhysicalPositiveZoom (Xw a) (c30rGlobalSharpTensor Qe s) μ η κ ε y
 let z := jh xc
 let f := actualGraphVerticalPhysicalSlope h
 let nphys := stationaryGraphNormalCoord g f z
 have hx : ContDiffAt ℝ 1 h xc :=
   (hs.contDiffAt (U.isOpen.mem_nhds xcU)).of_le (by simp)
 have hq : ContMDiffAt 𝓘(ℝ,SM×ℝ) CutModel 1 q (xc,h xc) :=
   ((full xc xcU (h xc)).2).of_le (by simp)

 have corrected:0<actualFillingCenteredNativePressure A' (F.nativeSharp s) 0 (P q₀)
      ((fun _=>0)∘(A'.chart (P q₀)).symm):=by
   rw [pnode]
   exact strict w hit
 have absNode :=
   finite_price_on_same_native_mark N Qe A' F P s (u:D→ℝ) uc U₀.2.2.1 q₀ pP
     reg corrected (Xw a) q h σ μ η κ ε sig ep.1 y
     O U xc xcU zO hx hq markQ flight (fun v hv=>⟨(full v hv (h v)).1,roof v hv⟩)
     det sym frame bt ct pressure m obs
 let ang : D→ℝ := fun p=>|((F.nativeSharp s).registerSameHeight 0 (u:D→ℝ) uc U₀.2.2.1).writtenFixedComparisonAngle
   (fun _=>0) p (A'.chart p p)|
 have paid : ang (P q₀)≤m := absNode
 exact ⟨hit,(congrArg ang pnode).symm.trans_le paid⟩

end SameTruePositiveMaterialSphere

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_same_physical_fixed_alpha_angular_measurement_pays_its_true_native_absolute_affine_angle
#print axioms EMClassification.Tod4.c30rTod2_the_same_positive_material_meridian_pays_its_one_original_native_absolute_affine_angle
