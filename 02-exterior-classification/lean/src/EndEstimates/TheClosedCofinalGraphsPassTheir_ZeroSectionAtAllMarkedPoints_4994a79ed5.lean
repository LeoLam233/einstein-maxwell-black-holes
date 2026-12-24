import C30RSeatEndsTheActualZeroTimeEventOfTheOrdinaryPositiveGravityClockUsesItsPreciseConstantRatioOnTheOriginalTwoGaussianAxesAndItsActualSpatialLabelR2
import C30RSeatEndsTheOrdinaryNormalizedMaterialGaussianOfEveryActuallyCountedPositiveGravityEndPaysItsWholeSignedSharpFamilyWithAllRindlerOrdersInItsOriginalAngularRoomsR2
import C30RSeatSpin.OriginalPhysicalTheSameStationaryErnstScalarIsJointlyContinuousOnTheTrueQuotientAndReadsEveryActualRetainedTimeR4
import C30RTod5TheOriginalCompactAngularBodyChoosesOneDepthAndOneSetOfNativeMetricPricesWithoutChangingAnyChartR5
import C30RTod6TheSameCountedOrdinaryAndMixedPositiveEndsPayTheOriginalCubeRootLapsePriceInTheirOwnPhysicalMaterialAngularCharts
import C30RSeatSpin.OriginalPhysicalTheSameContinuedSharpCofinalGraphsPayTheFinalOriginalSectionWithoutAnotherNativeShiftOrContactPrice
import C30RTod6TheSameGenuineGlobalZeroSectionInheritsItsActualUnscaledPhysicalBaseLapseAtEveryMarkFromTheFullFirstJetsAlongTheVerySameDiagonal
import C30RSeatSpin.OriginalPhysicalTheRetainedNativeComparisonSphereReadsItsSamePhysicalBaseNormalAndLapseR2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

private theorem actualJetPressureForTheUncutSection6
    (G : Cov2) (u : SpaceModel→ℝ) (x : SpaceModel) :
    actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay u x)=
      stationaryGraphPressure G (c30rHeightSlope u) (c30rHeightPoint u x) := by
  unfold actualGraphNativeFullJetPressure stationaryGraphPressure c30rHeightSlope
  simp only [actualGraphFullJetDisplay,actualGraphNativeFullJetEvent,c30rHeightPoint,
    ContinuousLinearEquiv.apply_symm_apply,horizonWrittenDualVector,WithLp.ofLp_toLp,
    endUnitAxis_basis]

private theorem actualJetEventForTheUncutSection6
    (u : SpaceModel→ℝ) (x : SpaceModel) :
    actualGraphNativeFullJetEvent (actualGraphFullJetDisplay u x)=c30rHeightPoint u x := by
  simp only [actualGraphNativeFullJetEvent,actualGraphFullJetDisplay,c30rHeightPoint]

/-- The uncut base lapse at zero is defined using the actual pulled tangent
of the original positive graph and the original Killing field. -/
noncomputable def c30rTod6UncutZeroUnitBaseKillingLapse
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H)(v:SpaceModel→ℝ):ℝ:=
  let z:=c30rHeightPoint v (c30rModelCenter H p)
  let m:=c30rSourceRoom D p z
  let G:=c30rGSharpFromOriginal D Q p 0
  let nSharp:=mfderiv STModel STModel (c30rSourceRoom D p) z (stationaryGraphNormalCoord G (c30rHeightSlope v) z)
  let nBase:TVec m:=(c30rGlobalL Q 0 m)^(-(1/3):ℝ) • nSharp
  show ℝ from -(c30rGlobalBaseTensor Q 0 m nBase (H.T m))

/-- No ambient unit normal or independent identification is a premise:
the real zero-section chart and its positive physical-law conormal
produce the true base normal and its pairing with the unchanged T.
The three orthogonal directions are the differential of its own roof. -/
theorem c30rTod6_the_original_uncut_zero_graph_owns_its_unit_base_normal_and_its_unscaled_Killing_lapse_is_exactly_the_full_native_jet_read
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H)(v:SpaceModel→ℝ)(vd:DifferentiableAt ℝ v (c30rModelCenter H p))
    (raw:c30rOldKillingNormAtBase D p<1)(law:c30rZeroPhysicalGraphLaw D Q p v):
    let x:=c30rModelCenter H p
    let z:=c30rHeightPoint v x
    let J:=actualGraphFullJetDisplay v x
    let G:=c30rGSharpFromOriginal D Q p 0
    let m:=c30rSourceRoom D p z
    let X:=mfderiv STModel STModel (c30rSourceRoom D p) z
    let f:=c30rHeightSlope v
    let nSharp:=X (stationaryGraphNormalCoord G f z)
    let nBase:TVec m:=(c30rGlobalL Q 0 m)^(-(1/3):ℝ) • nSharp
    c30rGlobalBaseTensor Q 0 m nBase nBase= -1 ∧
      (∀a:SpaceModel,c30rGlobalBaseTensor Q 0 m nBase (X (fderiv ℝ (actualGraphTiltedRepackImmersion v) x a))=0) ∧
      (0,actualGraphNativeFullJetEvent J)∈c30rTod5ActualOpenRawSharpRoom D Q p ∧
      0<actualGraphNativeFullJetPressure G J ∧
      c30rTod6UncutZeroUnitBaseKillingLapse D Q p v=
        (c30rSourceL D Q p 0 (actualGraphNativeFullJetEvent J))^(1/3:ℝ)/
           Real.sqrt (actualGraphNativeFullJetPressure G J):=by
  intro x z J G m X f nSharp nBase
  obtain ⟨inside,old⟩:=c30rGenuineHeightReadsOldNorm D p v
  have good:c30rOriginalF H m<1:=old.trans_lt raw
  have lp:0<c30rGlobalL Q 0 m:=c30rTrueGlobalLPositive Q 0 ⟨le_rfl,zero_le_one⟩ m good
  have pp:0<stationaryGraphPressure G f z:=law.2.2.2.1
  have sy:(G z).transpose=G z:=c30rPhysicalSharp_symmetric D Q p 0 z
  have dn:IsUnit (G z).det:=c30rPressure_forces_metric_nonsingular G f z pp
  have actual(a b:SpaceTimeModel):chartB G z a b=c30rGlobalSharpTensor Q 0 m (X a) (X b):=
    c30rTrueSharpChartAllTangentRead D Q p 0 z inside a b
  have sn:c30rGlobalSharpTensor Q 0 m nSharp nSharp= -1:=
    (actual _ _).symm.trans (c30rEveryTangentReadsRaisedNormal G f z sy pp).1
  obtain ⟨unit,pairs,_,paid⟩:=
    C30RSeatEnds.c30rTod6_at_a_true_material_event_the_actual_base_unit_normal_is_the_conformally_rescaled_sharp_normal_and_reads_the_same_physical_lapse
      Q 0 m nSharp lp sn
  have K:X (eAxis 0)=H.T m:=c30rSourceClockIsOriginal D p z inside
  have snK: -c30rGlobalSharpTensor Q 0 m nSharp (H.T m)=(Real.sqrt (stationaryGraphPressure G f z))⁻¹:=by
    rw [←K,←actual]
    exact c30rSharpMeasuredLapse G f z sy dn
  have jE:actualGraphNativeFullJetEvent J=z:=actualJetEventForTheUncutSection6 v x
  have jP:actualGraphNativeFullJetPressure G J=stationaryGraphPressure G f z:=actualJetPressureForTheUncutSection6 G v x
  have zeroRoom:(0,z)∈c30rTod5ActualOpenRawSharpRoom D Q p:=
    c30rTod5_the_closed_actual_parameter_interval_lives_inside_one_genuinely_open_original_metric_room_where_expected
      D Q p z inside 0 ⟨le_rfl,zero_le_one⟩ (Or.inr good)
  refine ⟨unit,?_,jE.symm ▸ zeroRoom,jP.symm ▸ pp,?_⟩
  · intro a
    apply pairs
    rw [←actual,actualGraph_same_tilted_repack_immersion_true_differential v x a vd,
      actualGraph_written_same_physical_normal_lowering G f z sy dn]
    have row:f z=(fun i=>fderiv ℝ v x (endUnitAxis i)):=by
      funext i
      change fderiv ℝ v (actualAxisRepack z).2 (endUnitAxis i)=_
      rw [c30rHeightPoint_spatial]
    rw [row,c30rLead14_actual_graph_conormal_coordinates_read_native_derivative,sub_self,neg_zero,zero_div]
  · change -c30rGlobalBaseTensor Q 0 m nBase (H.T m)=_
    rw [paid,snK,jE,jP,div_eq_mul_inv] <;> rfl

open Tod3.StationaryPrimitive Tod3.Recovery Tod3.StationaryRicci in
/-- On a real positive event with f ≤ 1/2 the physical Ernst factor is bounded
away from zero on the FULL parameter interval. No price for angular twist,
two potentials, a chosen normal, or a shrinking δ is required. -/
theorem c30rTod6_the_original_Ernst_factor_has_one_explicit_lower_bound_on_all_closed_parameters_at_every_true_event_of_small_old_stationary_norm
    (Q:ActualNormalizedErnstPotentials H)(s:ℝ)(hs:s∈Icc (0:ℝ) 1)(x:M)
    (small:c30rOriginalF H x≤1/2):
    (1+s)^2*sharpQ (c30rSourceLambda s) (c30rOriginalF H x)/4≤c30rGlobalL Q s x ∧
      (1/8:ℝ)≤c30rGlobalL Q s x:=by
  let f:=c30rOriginalF H x
  let χ:=actualPhysicalChi H Q.a Q.b Q.ψ s x
  let q:=1-c30rSourceLambda s*f
  have den:0<1+s:=by linarith only [hs.1]
  obtain ⟨lamNonneg,lamLe⟩:=c30rLambda_price s hs
  have sf:f≤(1/2:ℝ):=small
  have qh:(1/2:ℝ)≤q:=by
    dsimp only [q]
    linarith only [mul_le_mul_of_nonneg_left sf lamNonneg,
      mul_le_mul_of_nonneg_right lamLe (show (0:ℝ)≤1/2 by norm_num)]
  have qp:0<q:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) qh
  have real:χ.re=s+(1-s)*C30RphysicalEndpoint H Q.a Q.b x:=c30rPhysicalChi_re_segment Q s x
  have ar:2*χ.re=(1+s)*q+(1-s)*((Q.a x)^2+(Q.b x)^2):=by
    rw [real]
    dsimp only [q,f,c30rSourceLambda,c30rOriginalF,C30RphysicalEndpoint]
    field_simp [den.ne'] <;> ring
  have lo:(1+s)*q≤2*χ.re:=by
    linarith only [ar,mul_nonneg (sub_nonneg.mpr hs.2)
      (add_nonneg (sq_nonneg (Q.a x)) (sq_nonneg (Q.b x)))]
  have pq:=mul_nonneg den.le qp.le
  have sqBound:=mul_nonneg (sub_nonneg.mpr lo)
    (show 0≤2*χ.re+(1+s)*q by linarith only [lo,pq])
  have c:(1+s)^2*q/4≤Complex.normSq χ/q:=(le_div_iff₀ qp).mpr (by
    rw [Complex.normSq_apply]
    nlinarith only [sqBound,sq_nonneg χ.im])
  have mq:=mul_le_mul_of_nonneg_right
    (show (1:ℝ)≤(1+s)^2 by nlinarith only [hs.1,sq_nonneg s]) qp.le
  change (1+s)^2*q/4≤Complex.normSq χ/q ∧ (1/8:ℝ)≤Complex.normSq χ/q
  exact ⟨c,(by linarith only [mq,qh] : (1/8:ℝ)≤(1+s)^2*q/4).trans c⟩

/-- This is the actual registered future normal (including all three tangent
pairings), before using either an inner-end estimate or an opposite time
hand. Thus a genuine nondegenerate-end lower Ernst reserve and the
degenerate-end numerical f ≤ 1/2 estimate can pay the *same* reading. -/
theorem c30rTod6_the_true_final_lifted_unit_normal_has_physical_Killing_lapse_exactly_the_same_uncut_base_lapse_divided_by_the_original_Ernst_factor
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H)(v:SpaceModel→ℝ)(vd:DifferentiableAt ℝ v (c30rModelCenter H p))
    (raw:c30rOldKillingNormAtBase D p<1)
    (law:c30rZeroPhysicalGraphLaw D Q p v):
    let b:=c30rModelCenter H p
    let z:=c30rHeightPoint v b
    let y:=c30rSourceRoom D p z
    let L:=c30rGlobalL Q 0 y
    let A:=actualPhysicalD H Q.a Q.b Q.ψ 0 y
    let T:=H.T y
    let G:=c30rGSharpFromOriginal D Q p 0
    let ν:=mfderiv STModel STModel (c30rSourceRoom D p) z (stationaryGraphNormalCoord G (c30rHeightSlope v) z)
    let tangent:=mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p v) b
    let Nb:=c30rTod6UncutZeroUnitBaseKillingLapse D Q p v
    ∃l:TVec y→L[ℝ]ℝ,C30RNativeRegisteredGauge Q 0 y l ∧
      let E:=originalHorizontalLift H.g y T l 1 A (c30rSourceLambda 0)
        (sharpQ (c30rSourceLambda 0) (c30rOriginalF H y))
      let g':=c30rLocalTransformedFiber Q 0 y l
      let n:=E (L^(-(1/3):ℝ) • ν)
      g' n n= -1 ∧ (∀ a:SpaceModel,g' n (E (tangent a))=0) ∧
        0< -(g' T n) ∧
        -(g' T n)=c30rScaledPhysicalLapse 0 L (stationaryGraphPressure G (c30rHeightSlope v) z) ∧
        -(g' T n)=Nb/L:=by
  intro b z y L A T G ν tangent Nb
  obtain ⟨inside,mark⟩:=c30rGenuineHeightReadsOldNorm D p v
  have pp:0<stationaryGraphPressure G (c30rHeightSlope v) z:=law.2.2.2.1
  have gap:c30rOriginalF H y<1:=mark.trans_lt raw
  obtain ⟨l,reg,unit,ort,_,_,meas,pos⟩:=c30rTrueGraphRealizesHorizontalFrame
    D Q p 0 ⟨le_rfl,zero_lt_one⟩ v b vd inside gap pp
  have sq:Real.sqrt (1-(0:ℝ)^2)=1:=by norm_num
  simp only [sq,one_smul] at unit ort meas pos
  have nb:Nb=L^(1/3:ℝ)/Real.sqrt (stationaryGraphPressure G (c30rHeightSlope v) z):=by
    have t:=(c30rTod6_the_original_uncut_zero_graph_owns_its_unit_base_normal_and_its_unscaled_Killing_lapse_is_exactly_the_full_native_jet_read
      D Q p v vd raw law).2.2.2.2
    rw [actualJetEventForTheUncutSection6,actualJetPressureForTheUncutSection6] at t
    exact t
  have ratio:c30rScaledPhysicalLapse 0 L (stationaryGraphPressure G (c30rHeightSlope v) z)=Nb/L:=by
    rw [nb]
    simp only [c30rScaledPhysicalLapse,sq,one_mul,div_eq_mul_inv,_root_.mul_inv_rev] <;> ring
  exact ⟨l,reg,unit,ort,pos,meas,meas.trans ratio⟩

/-- The original physical small-norm reading may come from ANY one real old
height at the same orbit point. The future horizontal normal below is the
actual one in its registered gauge, not a redefinition by the lapse ratio.
The bound 8 is uniform at all the marks that the common room measures. -/
theorem c30rTod6_a_true_small_norm_reading_on_any_height_of_the_same_original_orbit_pays_the_true_final_lifted_lapse_from_the_uncut_base_unit_lapse
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H)(v witness:SpaceModel→ℝ)(vd:DifferentiableAt ℝ v (c30rModelCenter H p))
    (small:c30rOriginalF H (c30rLocalGraphInSpacetime D p witness (c30rModelCenter H p))≤1/2)
    (law:c30rZeroPhysicalGraphLaw D Q p v):
    let b:=c30rModelCenter H p
    let z:=c30rHeightPoint v b
    let y:=c30rSourceRoom D p z
    let L:=c30rGlobalL Q 0 y
    let A:=actualPhysicalD H Q.a Q.b Q.ψ 0 y
    let T:=H.T y
    let G:=c30rGSharpFromOriginal D Q p 0
    let ν:=mfderiv STModel STModel (c30rSourceRoom D p) z (stationaryGraphNormalCoord G (c30rHeightSlope v) z)
    let tangent:=mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p v) b
    let Nb:=c30rTod6UncutZeroUnitBaseKillingLapse D Q p v
    (1/8:ℝ)≤L ∧ ∃l:TVec y→L[ℝ]ℝ,C30RNativeRegisteredGauge Q 0 y l ∧
      let E:=originalHorizontalLift H.g y T l 1 A (c30rSourceLambda 0)
        (sharpQ (c30rSourceLambda 0) (c30rOriginalF H y))
      let g':=c30rLocalTransformedFiber Q 0 y l
      let n:=E (L^(-(1/3):ℝ) • ν)
      g' n n= -1 ∧ (∀ a:SpaceModel,g' n (E (tangent a))=0) ∧
        0< -(g' T n) ∧
        -(g' T n)=c30rScaledPhysicalLapse 0 L (stationaryGraphPressure G (c30rHeightSlope v) z) ∧
        -(g' T n)=Nb/L ∧ |-(g' T n)|≤8*|Nb|:=by
  intro b z y L A T G ν tangent Nb
  obtain ⟨inside,mark⟩:=c30rGenuineHeightReadsOldNorm D p v
  have old:c30rOldKillingNormAtBase D p≤1/2:=
    (c30rGenuineHeightReadsOldNorm D p witness).2.symm.le.trans small
  have m:c30rOriginalF H y≤1/2:=mark.le.trans old
  have floor:(1/8:ℝ)≤L:=
    (c30rTod6_the_original_Ernst_factor_has_one_explicit_lower_bound_on_all_closed_parameters_at_every_true_event_of_small_old_stationary_norm
      Q 0 ⟨le_rfl,zero_le_one⟩ y m).2
  have lp:0<L:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1/8) floor
  obtain ⟨l,reg,unit,ort,pos,meas,ratio⟩:=
    c30rTod6_the_true_final_lifted_unit_normal_has_physical_Killing_lapse_exactly_the_same_uncut_base_lapse_divided_by_the_original_Ernst_factor D Q p v vd (old.trans_lt (by norm_num)) law
  have bound:|Nb/L|≤8*|Nb|:=by
    rw [abs_div,abs_of_pos lp]
    apply (div_le_iff₀ lp).mpr
    nlinarith only [mul_nonneg (abs_nonneg Nb) (show 0≤8*L-1 by linarith only [floor])]
  refine ⟨floor,l,reg,unit,ort,pos,meas,ratio,?_⟩
  rw [ratio]
  exact bound

/-- Strengthen the original uncut section theorem on the SAME actual
cofinal fillings, under exactly its original compactness inputs. Besides
all the original fields, its diagonal gives each marked point the full
first jet and the limit of the BASE lapse as measured in the actually
solved compact native charts. No chart equivalence, normal to identify,
extra lapse inequality or second global section is input. -/
theorem c30rTod6_the_actual_retained_native_filling_pressures_converge_to_the_unit_base_normal_of_one_global_uncut_horizontal_section_along_its_same_full_first_jet_diagonal
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (Y : ℕ→Type*) [∀ n,TopologicalSpace (Y n)] [∀ n,T2Space (Y n)]
    [∀ n,ChartedSpace SpaceModel (Y n)] [∀ n,IsManifold CutModel ∞ (Y n)]
    (A : ∀ n,ActualSpatialMetricAtlas (Y n)) (F : ∀ n,C30RTod5ActualSameFillingSharpFamily (A n))
    (L : ∀ n,ℝ→Y n→ℝ) (e : ∀ n,OpenPartialHomeomorph (C30RBase H) (Y n))
    (q₀ : C30RBase H) (t : ℕ→ℝ) (tL : Tendsto t atTop (𝓝 0))
    (h : ∀ n,Y n→ᵇℝ) (sol : ∀ n,C30RTod5ActualNormalizedSharpZero (F n) (e n q₀) (t n) (h n))
    (C : ∀ n b,ContDiffOn ℝ ∞ (h n∘((A n).chart b).symm) ((A n).chart b).target)
    (raw : ∀ p,c30rOldKillingNormAtBase D p<1)
    (contact : ∀ p,∀ᶠ n in atTop,
      let b := e n p
      t n∈Icc (0:ℝ) 1 ∧ (A n).chart b b=c30rModelCenter H p ∧
      L n (t n) b=c30rSourceL D Q p (t n) (c30rBaseOrigin H p) ∧
      0≤c30rTod5NativeSharpContactGap (F n) (L n) (t n) (h n) b) :
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    let u := fun n q=>h n (e n q)
    (∀ p : C30RBase H,
      let x := c30rModelCenter H p
      let w := fun n=>c30rNativeHeight H (u n) p
      let G := fun r=>c30rGSharpFromOriginal D Q p r
      ∃ (V : Set SpaceModel) (N : ℕ) (lo hi : ℝ),
      IsOpen V ∧ V⊆(extChartAt CutModel p).target ∧
      (∀ y∈V,∀ v : SpaceModel→ℝ,c30rOriginalF H (c30rLocalGraphInSpacetime D p v y)<1) ∧
      (∀ n≥N,∀ y∈V,w n y∈Icc lo hi) ∧
      (∀ n≥N,V⊆((A n).chart (e n p)).target) ∧
      (∀ n≥N,EqOn (w n) (h n∘((A n).chart (e n p)).symm) V) ∧
      (∀ n≥N,∀ a y,y∈V→G (t n) (actualAxisRepack.symm (a,y))=
        ((F n).nativeSharp (t n)).metricAt 0 (e n p) (actualAxisRepack.symm (a,y))) ∧
      Nonempty (C30RTod5SharpCoreComparisonOrbitRoom G t w 0 x V N)) →

    let jet:=fun (p:C30RBase H)(f:C30RBase H→ℝ)=>actualGraphFullJetDisplay (c30rNativeHeight H f p) (c30rModelCenter H p)
    let native:=fun (n:ℕ)(p:C30RBase H)=>(L n (t n) (e n p))^(1/3:ℝ)/
       Real.sqrt (actualFillingCenteredNativePressure (A n) ((F n).nativeSharp (t n)) 0 (e n p)
           (h n∘((A n).chart (e n p)).symm))
    ∃ (d : ℕ→ℕ) (w : C30RBase H→ℝ) (σ : C30RBase H→H.actualOutsideOpen),
      StrictMono d ∧ ContMDiff CutModel RModel ∞ w ∧ w q₀=0 ∧
      ContMDiff CutModel STModel ∞ σ ∧
      ∀ p,σ p=D.product (w p,p) ∧ H.actualOrbitProjection (σ p)=p ∧
        c30rZeroPhysicalGraphLaw D Q p (c30rNativeHeight H w p) ∧
        c30rZeroMeasuredSectionAt D Q p (c30rNativeHeight H w p) ∧
        c30rZeroIntrinsicGeometryAt D Q p (c30rNativeHeight H w p) ∧
        Tendsto (fun n=>u (d n) p) atTop (𝓝 (w p)) ∧
        Tendsto (fun n=>jet p (u (d n))) atTop (𝓝 (jet p w)) ∧
        Tendsto (fun n=>native (d n) p) atTop (𝓝 (c30rTod6UncutZeroUnitBaseKillingLapse D Q p (c30rNativeHeight H w p))) := by
  classical
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro u physicalRooms jet native
  obtain ⟨d,w,σ,dm,ws,wq,σs,output⟩:=
    c30rTod2_the_same_actual_continued_positive_maximal_graphs_produce_the_uncut_horizontal_section_with_no_separate_original_lapse_assumption
      D Q Y A F L e q₀ t tL h sol C raw contact physicalRooms
  let N(n:ℕ):=(F n).nativeSharp (t n)
  have same(n:ℕ):=c30rTod2_the_true_sharp_atlas_has_no_second_native_shift_at_any_auxiliary_parameter
    (A n) (F n) (t n) (t n) (h n)
  have P(n:ℕ):(N n).pressureAdmissible (t n) (h n):=(same n).2.1.mpr (sol n).2.2.1
  have Z(n:ℕ):actualFillingCompactADMPhysicalResidual (A n) (N n) (t n) (h n)=0:=(same n).2.2.trans (sol n).2.2.2
  have localPrice(p:C30RBase H):
      (∀ ε>0,∃a:ℕ,∀ᶠ q in 𝓝 p,∀n≥a,dist (u n q) (u n p)<ε) ∧
      ∀b:ℕ→ℕ,StrictMono b→Nonempty (C30RTod5CofinalOriginalFirstJetRoom D Q 0 u b p):=by
    obtain ⟨V,k,lo,hi,Vo,Vt,f,height,tar,rd,met,real⟩:=physicalRooms p
    have g:∀n≥k,∀a y,y∈V→c30rGSharpFromOriginal D Q p (t n) (actualAxisRepack.symm (a,y))=
        (N n).metricAt (t n) (e n p) (actualAxisRepack.symm (a,y)):=by
      intro n nk a y hy
      rw [(same n).1]
      exact met n nk a y hy
    exact (c30rTod5_one_original_sharp_comparison_room_produces_all_its_cofinal_native_first_jet_limits
      D Q p Y A N (fun n=>e n p) h t 0 ⟨le_rfl,zero_le_one⟩ tL u C P Z V Vo k lo hi Vt
        (Or.inr f) height tar rd g real).2
  have val(p:C30RBase H):Tendsto (fun n=>u (d n) p) atTop (𝓝 (w p)):=(output p).2.2.2.2.2
  have jl:=c30rTod6_the_actual_cofinal_global_height_and_all_its_original_centered_first_jets_converge_along_one_and_the_same_diagonal
    D Q 0 u d dm w val (fun p=>(localPrice p).1) (fun p=>(localPrice p).2)
  refine ⟨d,w,σ,dm,ws,wq,σs,?_⟩
  intro p
  obtain ⟨point,proj,law,shape,geom,value⟩:=output p
  let x:=c30rModelCenter H p
  let v:=c30rNativeHeight H w p
  let anchor:=jet p w
  let price:=fun (s:ℝ)(J:ActualGraphFullJet)=>
    (c30rSourceL D Q p s (actualGraphNativeFullJetEvent J))^(1/3:ℝ)/
      Real.sqrt (actualGraphNativeFullJetPressure (c30rGSharpFromOriginal D Q p s) J)
  obtain ⟨_,_,room,pp,trueBase⟩:=
    c30rTod6_the_original_uncut_zero_graph_owns_its_unit_base_normal_and_its_unscaled_Killing_lapse_is_exactly_the_full_native_jet_read
      D Q p v (c30rSmoothOrbitHeightIsDifferentiableInItsOwnChart H w ws p) (raw p) law
  have lim:Tendsto (fun n=>price (t (d n)) (jet p (u (d n)))) atTop (𝓝 (price 0 anchor)):=
    c30rTod6_the_actual_unscaled_base_lapse_converges_on_the_same_physical_first_jet_diagonal_at_parameter_zero
      D Q p (t∘d) (fun n=>jet p (u (d n))) anchor (tL.comp dm.tendsto_atTop) (jl p) room pp
  obtain ⟨V,k,lo,hi,Vo,_,_,_,_,height,field,⟨P₀⟩⟩:=physicalRooms p
  have xV:=P₀.sub P₀.xV
  have agrees:∀ᶠ n in atTop,price (t n) (jet p (u n))=native n p:=by
    filter_upwards [eventually_ge_atTop k,contact p] with n nk c
    obtain ⟨sIn,xc,scale,cap⟩:=c
    have met(a:ℝ):(F n).G (t n) (e n p) x=c30rGSharpFromOriginal D Q p (t n) (actualAxisRepack.symm (a,x)):=by
      have m:=(field n nk a x xV).symm
      have g:=(F n).nativeSharpReadsAllOriginalMetricSlots (t n) 0 (e n p) x
      exact g.symm.trans (by simpa only [actualFillingNativeADMRead,ActualFillingNativeADMAtlas.metricAt,
        ContinuousLinearEquiv.apply_symm_apply] using m)
    have r:=c30rTod2_the_same_late_filled_contact_cap_is_the_actual_uncut_measured_lapse_to_mass_inequality
      D Q (A n) (F n) (L n) (t n) sIn (e n p) p (h n) (u n) (raw p) V Vo xV xc
        (height n nk) met scale (sol n).2.2.1
    let v':=c30rNativeHeight H (u n) p
    let a:=t n
    have eL:c30rSourceL D Q p a (actualGraphNativeFullJetEvent (jet p (u n)))=
        (c30rPhysicalReadout D Q a (u n) p).2.1:=
      congrArg (c30rSourceL D Q p a) (actualJetEventForTheUncutSection6 v' x)
    have eP:actualGraphNativeFullJetPressure (c30rGSharpFromOriginal D Q p a) (jet p (u n))=
        (c30rPhysicalReadout D Q a (u n) p).2.2:=actualJetPressureForTheUncutSection6 _ v' x
    exact congrArg₂ (fun l b:ℝ=>l^(1/3:ℝ)/Real.sqrt b) (eL.trans r.2.2.1) (eP.trans r.2.2.2.1)
  refine ⟨point,proj,law,shape,geom,value,jl p,?_⟩
  rw [trueBase]
  exact lim.congr' (dm.tendsto_atTop.eventually agrees)

/-- The graph readout of the genuine Ernst scalar is the zero-time value of that very orbit, independently of its graph height. -/
private theorem sameTrueZeroTimeErnstAtAnyOriginalHeight6
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (s:ℝ)(w:C30RBase H→ℝ)(p:C30RBase H):
    c30rGlobalL Q s (D.product (0,p)).val=(c30rPhysicalReadout D Q s w p).2.1:=by
  letI:=H.actualOrbitChartedSpace
  let E:=extChartAt CutModel p
  let y:=E p
  let h:=c30rNativeHeight H w p
  have ps:p∈E.source:=mem_extChartAt_source _
  have ys:y∈E.target:=E.map_source ps
  have rd:=c30rTod2_the_literal_original_L_on_the_quotient_reads_the_identical_scalar_at_every_true_stationary_time
    D Q p s (h y) y ys
  change c30rTod2OriginalStationaryComparisonL D Q s (E.symm (E p))=
    c30rSourceL D Q p s (actualAxisRepack.symm (h y,y)) at rd
  rw [E.left_inv ps] at rd
  exact rd

private theorem c30rTod6_same_stationary_Ernst_on_any_real_time_of_its_own_original_orbit
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H)(s t:ℝ):
    c30rGlobalL Q s (D.product (0,p)).val=c30rGlobalL Q s (D.product (t,p)).val:=by
  letI:=H.actualOrbitChartedSpace
  let E:=extChartAt CutModel p
  have po:p∈E.source:=mem_extChartAt_source _
  have yo:E p∈E.target:=E.map_source po
  have R:=c30rTod2_the_literal_original_L_on_the_quotient_reads_the_identical_scalar_at_every_true_stationary_time D Q p s t (E p) yo
  change c30rGlobalL Q s (D.product (0,E.symm (E p))).val=c30rGlobalL Q s (c30rSourceRoom D p (actualAxisRepack.symm (t,E p))) at R
  rw [E.left_inv po] at R
  have ev:c30rSourceRoom D p (actualAxisRepack.symm (t,E p))=(D.product (t,p)).val:=by
    unfold c30rSourceRoom
    simp only [ContinuousLinearEquiv.apply_symm_apply,E,(extChartAt CutModel p).left_inv po]
  exact R.trans (congrArg (c30rGlobalL Q s) ev)

open C30RSeatEnds Metric Topology ClassificationInput in
/-- A price paid on a single physical angular chart may depend on the chart;
the compact marked body has one radius and one positive Ernst factor price,
chosen before every parameter and every actual filling height. No extension
of the physical fields into a virtual corner is assumed. -/
theorem c30rTod6_the_same_genuine_nonzero_null_rulers_and_continuous_angular_receivers_pay_one_original_Ernst_lower_price_before_all_small_radii_parameters_and_late_heights
    {C:Type*}[TopologicalSpace C][CompactSpace C]
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (q:ℝ×C→C30RBase H)(θ:C→OpenPartialHomeomorph C (ℝ×ℝ))
    (cover:∀y,y∈(θ y).source)(X:C→SpaceTimeModel→M)(U:C→Set SpaceTimeModel)
    (μ ν:ℝ)(μp:0<μ)(νp:0<ν)
    (price:∀y,c30rTod6OriginalComparisonBaseFactorMeasuredOnItsActualPositiveMaterialRoom Q
       (X y) (c30rTod5LiftArmScreen ((θ y) y)) (U y))
    (identity:∀i,∃e>0,∀ρ∈Ioo (0:ℝ) e,∀y∈(θ i).source,
       let z:=c30rTod5LiftArmScreen ((θ i) y)+ρ • (μ • eAxis 0+ν • eAxis 1)
       z∈U i→∃t:ℝ,X i z=(D.product (t,q (ρ,y))).val):
    ∃r>0,∃c>0,∀ρ∈Ioo (0:ℝ) r,∀y:C,∀s∈Icc (0:ℝ) 1,∀w:C30RBase H→ℝ,
      c≤(c30rPhysicalReadout D Q s w (q (ρ,y))).2.1:=by
  classical
  let Budget(r c _ : ℝ)(y:C):Prop:=∀ρ∈Ioo (0:ℝ) r,∀s∈Icc (0:ℝ) 1,
    c≤c30rGlobalL Q s (D.product (0,q (ρ,y))).val
  have mono:∀{r a B r' a' B':ℝ},r'≤r→a'≤a→B≤B'→∀y,Budget r a B y→Budget r' a' B' y:=by
    intro r a B r' a' B' rr aa _ y h ρ hρ s hs
    exact aa.trans (h ρ ⟨hρ.1,hρ.2.trans_le rr⟩ s hs)
  have loc(i:C):∃r a B:ℝ,0<r ∧ 0<a ∧ 0≤B ∧ ∃V:Set C,IsOpen V ∧ i∈V ∧ ∀y∈V,Budget r a B y:=by
    obtain ⟨r,rp,a,ap,b,_,near,phys⟩:=price i
    obtain ⟨e,ep,pull⟩:=identity i
    let x:=c30rTod5LiftArmScreen ((θ i) i)
    let j:=fun v:ℝ×C=>c30rTod5LiftArmScreen ((θ i) v.2)+v.1 • (μ • eAxis 0+ν • eAxis 1)
    have z:j (0,i)=x:=by simp [j,x]
    have tc:ContinuousAt (fun v:ℝ×C=>(θ i) v.2) (0,i):=((θ i).continuousAt (cover i)).comp continuous_snd.continuousAt
    have lc:Continuous c30rTod5LiftArmScreen:=(continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
    have jc:ContinuousAt j (0,i):=(lc.continuousAt.comp tc).add (continuousAt_fst.smul continuousAt_const)
    have jb:∀ᶠv:ℝ×C in 𝓝 (0,i),j v∈ball x r:=(z ▸ jc.tendsto).eventually (isOpen_ball.mem_nhds (mem_ball_self rp))
    have tSrc:∀ᶠv:ℝ×C in 𝓝 (0,i),v.2∈(θ i).source:=continuous_snd.continuousAt.eventually ((θ i).open_source.mem_nhds (cover i))
    have ltE:∀ᶠv:ℝ×C in 𝓝 (0,i),v.1<e:=continuous_fst.continuousAt.eventually (Iio_mem_nhds ep)
    have all:∀ᶠv:ℝ×C in 𝓝 (0,i),0<v.1→∀s∈Icc (0:ℝ) 1,
        a^3≤c30rGlobalL Q s (D.product (0,q v)).val:=by
      filter_upwards [jb,tSrc,ltE] with v hv src sml
      intro pos s hs
      have axes:j v 0=v.1*μ ∧ j v 1=v.1*ν:=by
        simp [j,c30rTod5LiftArmScreen,eAxis,smul_eq_mul]
      have za:0<j v 0:=by rw [axes.1]; exact mul_pos pos μp
      have zb:0<j v 1:=by rw [axes.2]; exact mul_pos pos νp
      obtain ⟨lower,_,Lp⟩:=phys (j v) hv za zb s hs
      let L:=c30rGlobalL Q s (X i (j v))
      have correct:(L^(1/3:ℝ))^3=L:=by
        rw [←Real.rpow_natCast,←Real.rpow_mul Lp.le]
        norm_num [L]
      have cubed:a^3≤(L^(1/3:ℝ))^3:=pow_le_pow_left₀ ap.le lower 3
      obtain ⟨t,evt⟩:=pull v.1 ⟨pos,sml⟩ v.2 src (near hv)
      calc
        a^3≤L:=cubed.trans_eq correct
        _=c30rGlobalL Q s (D.product (t,q v)).val:=congrArg (c30rGlobalL Q s) evt
        _=c30rGlobalL Q s (D.product (0,q v)).val:=(c30rTod6_same_stationary_Ernst_on_any_real_time_of_its_own_original_orbit D Q (q v) s t).symm
    rw [Filter.Eventually,nhds_prod_eq] at all
    obtain ⟨S,hS,V,hV,sub⟩:=Filter.mem_prod_iff.mp all
    obtain ⟨r',r'p,rr⟩:=Metric.mem_nhds_iff.mp hS
    obtain ⟨W,WV,Wo,iW⟩:=mem_nhds_iff.mp hV
    refine ⟨r',a^3,0,r'p,pow_pos ap 3,le_rfl,W,Wo,iW,?_⟩
    intro y wy ρ hρ s hs
    have rb:ρ∈ball (0:ℝ) r':=by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hρ.1]
      exact hρ.2
    exact sub (show (ρ,y)∈S×ˢV from ⟨rr rb,WV wy⟩) hρ.1 s hs
  obtain ⟨r,c,B,rp,cp,_,all⟩:=c30rTod5_a_single_late_physical_radius_and_spatial_lower_bound_fit_every_true_angular_chart Budget (@mono) loc
  refine ⟨r,rp,c,cp,?_⟩
  intro ρ hρ y s hs w
  exact (all y ρ hρ s hs).trans_eq (sameTrueZeroTimeErnstAtAnyOriginalHeight6 D Q s w (q (ρ,y)))

open C30RSeatEnds Metric Topology ClassificationInput WedgeEdge in
/-- The normalized ordinary end pays the whole original cut, not an
arbitrary extension of Ernst data off the positive material wedge. -/
theorem c30rTod6_every_real_ordinary_gaussian_clock_in_either_hand_pays_one_unscaled_Ernst_lower_price_on_its_actual_whole_marked_log_tail
    [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (qa:D.electric=Q.a)(qb:D.magnetic=Q.b)(qψ:D.twist=Q.ψ)
    (R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)
    [CompactSpace ↥c.val](up:Bool)(T:ℝ)(tp:0<T)(N:PhysicalReferenceForOneOriginalMark R c)
    (ch:ChartedSpace (ℝ×ℝ) ↥c.val)
    (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(n:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch N.P u V n κ)
    (q:ℝ×↥c.val→C30RBase H)(l:ℝ) :
    let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • n w)
    (∀s>l,∀y,(D.product (0,q (s,y))).val=J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y)) →
    ∃r>0,∃a>0,∀ρ∈Ioo (0:ℝ) r,∀y:↥c.val,∀s∈Icc (0:ℝ) 1,∀w:C30RBase H→ℝ,
      a≤(c30rPhysicalReadout D Q s w (q (-Real.log ρ,y))).2.1 := by
  classical
  letI : ChartedSpace (ℝ×ℝ) ↥c.val := ch
  letI : IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥c.val := model.2.1
  intro J timeZero
  let P:=fun z:ℝ×↥c.val=>N.P.eval z.1 z.2
  have ps:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) 𝓘(ℝ,ℝ×ℝ) ∞ P:=model.2.2.2.2.2.2.2.2.1
  have loc(i:↥c.val):∃A:ActualNativeGaussianFermiWriter H J κ T i,
      c30rTod6OriginalComparisonBaseFactorMeasuredOnItsActualPositiveMaterialRoom Q (actualArmSpacetimeRead J κ i)
        (c30rTod5LiftArmScreen ((chartAt (ℝ×ℝ) i) i)) A.O := by
    obtain ⟨A,foot,act,_⟩:=the_same_normalized_positive_gravity_ordinary_material_end_owns_a_complete_signed_Rindler_field_reader_on_each_original_angular_room_and_the_real_stationary_action_at_all_times R c up T tp N ch u V n κ kp model i
    refine ⟨A,?_⟩
    exact c30rTod6_the_original_ordinary_positive_gaussian_in_either_time_orientation_pays_the_actual_comparison_base_lapse_scale_on_its_own_physical_arm H D Q qa qb qψ J up κ T kp.ne' P ps N.P.zero i A foot act
  choose A prices using loc
  let μ:=Real.sqrt (κ/2)
  have mp:0<μ:=Real.sqrt_pos.mpr (half_pos kp)
  refine c30rTod6_the_same_genuine_nonzero_null_rulers_and_continuous_angular_receivers_pay_one_original_Ernst_lower_price_before_all_small_radii_parameters_and_late_heights D Q (fun ry=>q (-Real.log ry.1,ry.2)) (chartAt (ℝ×ℝ))
    (fun i=>mem_chart_source (ℝ×ℝ) i) (actualArmSpacetimeRead J κ) (fun i=>(A i).O) μ μ⁻¹ mp (inv_pos.mpr mp) prices ?_
  intro i
  refine ⟨Real.exp (-l),Real.exp_pos _,?_⟩
  intro ρ hr y ys z _
  have dl:l< -Real.log ρ:=by
    have h:=Real.strictMonoOn_log hr.1 (Real.exp_pos _) hr.2
    rw [Real.log_exp] at h
    linarith
  have ex:Real.exp (-(-Real.log ρ))=ρ:=by rw [neg_neg,Real.exp_log hr.1]
  have physical:= (the_positive_ordinary_terminal_clock_has_its_exact_source_point_at_the_fixed_square_root_ratio_in_every_actual_gaussian_arm J κ kp i y ys (-Real.log ρ)).2.2
  rw [ex] at physical
  have native:=timeZero (-Real.log ρ) dl y
  rw [ex] at native
  exact ⟨0,physical.trans native.symm⟩

open C30RSeatEnds Metric Topology ClassificationInput WedgeEdge in
/-- On both mixed types the zero-time original mark and the chart label
differ by the given homeomorphism. The same two equal positive radii
recover this very mark, even when the chart origin has no spacetime event. -/
theorem c30rTod6_both_types_of_actual_mixed_positive_ends_pay_one_original_Ernst_lower_price_on_their_whole_marked_log_tails_in_the_same_physical_receipt
    {B C:Type*}[TopologicalSpace B][TopologicalSpace C][CompactSpace C]
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (qa:D.electric=Q.a)(qb:D.magnetic=Q.b)(qψ:D.twist=Q.ψ)(mark:B≃ₜC)
    (Y:(ℝ×ℝ)×C→M)(κ η:ℝ)(ep:0<η)
    (F:ℝ×C→C)(fc:Continuous F)(id₀:∀y,F (0,y)=y)
    (act:∀p∈truePositiveNormalSquare η,∀s:ℝ,
      (Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
      Y ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,y))=H.flow.eval s (Y (p,y)))
    (A:∀y:C,OriginalCountedPhysicalRindlerPatch H Y κ y)
    (q:ℝ×B→C30RBase H)(l:ℝ)
    (evt:∀s>l,∀y,(D.product (0,q (s,y))).val=Y ((Real.exp (-s),Real.exp (-s)),mark y)):
    ∃r>0,∃a>0,∀ρ∈Ioo (0:ℝ) r,∀y:B,∀s∈Icc (0:ℝ) 1,∀w:C30RBase H→ℝ,
      a≤(c30rPhysicalReadout D Q s w (q (-Real.log ρ,y))).2.1:=by
  classical
  let S:=fun ry:ℝ×C=>q (-Real.log ry.1,mark.symm ry.2)
  have cov(i:C):i∈(A i).θ.source:=(A i).use (A i).center
  have pc(i:C):c30rTod6OriginalComparisonBaseFactorMeasuredOnItsActualPositiveMaterialRoom Q (A i).X (c30rTod5LiftArmScreen ((A i).θ i)) (A i).O:=
    c30rTod6_the_original_wholly_or_partly_attained_positive_end_pays_the_true_physical_base_normal_scale_on_its_own_material_room H D Q qa qb qψ Y κ η ep F fc id₀ act i (A i)
  have cut(i:C):∃e>0,∀ρ∈Ioo (0:ℝ) e,∀y∈(A i).θ.source,
      let z:=c30rTod5LiftArmScreen ((A i).θ y)+ρ • ((1:ℝ) • eAxis 0+(1:ℝ) • eAxis 1)
      z∈(A i).O→∃t:ℝ,(A i).X z=(D.product (t,S (ρ,y))).val:=by
    refine ⟨Real.exp (-l),Real.exp_pos _,?_⟩
    intro ρ hr y ys z zo
    have dl:l< -Real.log ρ:=by
      have h:=Real.strictMonoOn_log hr.1 (Real.exp_pos _) hr.2
      rw [Real.log_exp] at h
      linarith
    have axes:z 0=ρ ∧ z 1=ρ ∧ (z 2,z 3)=(A i).θ y:=by
      simp [z,c30rTod5LiftArmScreen,eAxis]
    have xt:=(A i).positive_room z zo (axes.1.symm ▸ hr.1) (axes.2.1.symm ▸ hr.1)
    have same:(A i).X z=Y ((ρ,ρ),y):=by rw [xt.2.2.1,axes.1,axes.2.1,axes.2.2,(A i).θ.left_inv ys]
    have old:=evt (-Real.log ρ) dl (mark.symm y)
    rw [neg_neg,Real.exp_log hr.1,mark.apply_symm_apply] at old
    exact ⟨0,same.trans old.symm⟩
  obtain ⟨r,rp,a,ap,out⟩:=c30rTod6_the_same_genuine_nonzero_null_rulers_and_continuous_angular_receivers_pay_one_original_Ernst_lower_price_before_all_small_radii_parameters_and_late_heights D Q S (fun i=>(A i).θ) cov (fun i=>(A i).X) (fun i=>(A i).O) 1 1 zero_lt_one zero_lt_one pc cut
  exact ⟨r,rp,a,ap,fun ρ h y s hs w=>by simpa only [S,mark.symm_apply_apply] using out ρ h (mark y) s hs w⟩


/-- The finite positive ends need no new estimate of f at infinity in the
raw chart. A lower price earned on the genuine positive wedge (as in the
ordinary and mixed physical factor theorem) is enough, and a different
late index may be used on every radius. -/
theorem c30rTod6_the_genuine_measured_Ernst_lower_price_on_the_same_original_small_spheres_transfers_their_uncut_base_lapse_to_the_registered_horizontal_inner_trace
    {C:Type*}[TopologicalSpace C]
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (w:C30RBase H→ℝ)(l:OpenPartialHomeomorph (C30RBase H) (ℝ×C))(b:ℝ)
    (native:ℕ→C30RBase H→ℝ)
    (smooth:letI:=H.actualOrbitChartedSpace;letI:=H.actualOrbitIsManifold;ContMDiff CutModel RModel ∞ w)
    (law:∀p∈l.source,c30rZeroPhysicalGraphLaw D Q p (c30rNativeHeight H w p))
    (lim:∀p∈l.source,Tendsto (fun n=>native n p) atTop
      (𝓝 (c30rTod6UncutZeroUnitBaseKillingLapse D Q p (c30rNativeHeight H w p))))
    (c:ℝ)(cp:0<c)
    (measured:∀η>0,∃r>0,∀ρ∈Ioo (0:ℝ) r,∀p∈l.source,(l p).1= -Real.log ρ→
      c30rOldKillingNormAtBase D p<1 ∧ c≤(c30rPhysicalReadout D Q 0 w p).2.1 ∧
      ∀ᶠ n in atTop,|native n p|≤η):
    ∀ε>0,∃d>b,∀p∈l.source,d≤(l p).1→
      let a:=c30rPhysicalReadout D Q 0 w p
      |c30rScaledPhysicalLapse 0 a.2.1 a.2.2|<ε:=by
  intro ε ep
  obtain ⟨r,rp,good⟩:=measured (ε*c/2) (by positivity)
  let cut:=max b (-Real.log r)+1
  refine ⟨cut,by dsimp only [cut];linarith only [le_max_left b (-Real.log r)],?_⟩
  intro p hp deep
  let ρ:=Real.exp (-(l p).1)
  have ex: -(l p).1<Real.log r:=by
    dsimp only [cut] at deep
    linarith only [le_max_right b (-Real.log r),deep]
  have ρr:ρ<r:=(Real.exp_lt_exp.mpr ex).trans_eq (Real.exp_log rp)
  have coord:(l p).1= -Real.log ρ:=by dsimp only [ρ];rw [Real.log_exp];ring
  obtain ⟨raw,floor,small⟩:=good ρ ⟨Real.exp_pos _,ρr⟩ p hp coord
  let v:=c30rNativeHeight H w p
  let Nb:=c30rTod6UncutZeroUnitBaseKillingLapse D Q p v
  have final:|Nb|≤ε*c/2:=le_of_tendsto (lim p hp).abs small
  obtain ⟨l',reg,unit,ort,positive,trueN,ratio⟩:=
    c30rTod6_the_true_final_lifted_unit_normal_has_physical_Killing_lapse_exactly_the_same_uncut_base_lapse_divided_by_the_original_Ernst_factor D Q p v (c30rSmoothOrbitHeightIsDifferentiableInItsOwnChart H w smooth p) raw (law p hp)
  intro a
  have paid:c30rScaledPhysicalLapse 0 a.2.1 a.2.2=Nb/a.2.1:=trueN.symm.trans ratio
  have lp:0<a.2.1:=cp.trans_le floor
  rw [paid,abs_div,abs_of_pos lp]
  apply (div_lt_iff₀ lp).mpr
  have fac:ε*c≤ε*a.2.1:=mul_le_mul_of_nonneg_left floor ep.le
  linarith only [final,fac,mul_pos ep cp]

/-- All small physical spheres, not just one convenient scale, give the
entire logarithmic end of the one final section. Each cut may have its own
late filling threshold. Its angular marks all refer to this same original
chart. The final numerical quantity is the actual registered lapse of the
horizontal unit normal, not the base lapse of the compact fillings. -/
theorem c30rTod6_all_sufficiently_small_measured_original_spheres_force_uniform_decay_of_the_actual_horizontal_lapse_of_the_same_final_zero_section_along_its_whole_counted_log_tail
    {C:Type*}[TopologicalSpace C]
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (w:C30RBase H→ℝ)(l:OpenPartialHomeomorph (C30RBase H) (ℝ×C))(b:ℝ)
    (native:ℕ→C30RBase H→ℝ)
    (smooth:letI:=H.actualOrbitChartedSpace;letI:=H.actualOrbitIsManifold;ContMDiff CutModel RModel ∞ w)
    (law:∀p∈l.source,c30rZeroPhysicalGraphLaw D Q p (c30rNativeHeight H w p))
    (lim:∀p∈l.source,Tendsto (fun n=>native n p) atTop
      (𝓝 (c30rTod6UncutZeroUnitBaseKillingLapse D Q p (c30rNativeHeight H w p))))
    (measured:∀η>0,∃r>0,∀ρ∈Ioo (0:ℝ) r,∀p∈l.source,(l p).1= -Real.log ρ→
      c30rOriginalF H (D.product (0,p)).val≤1/2 ∧ ∀ᶠ n in atTop,|native n p|≤η):
    ∀ε>0,∃d>b,∀p∈l.source,d≤(l p).1→
      let a:=c30rPhysicalReadout D Q 0 w p
      |c30rScaledPhysicalLapse 0 a.2.1 a.2.2|<ε:=by
  intro ε ep
  obtain ⟨r,rp,good⟩:=measured (ε/16) (by positivity)
  let cut:=max b (-Real.log r)+1
  have bc:b<cut:=by dsimp only [cut];linarith only [le_max_left b (-Real.log r)]
  refine ⟨cut,bc,?_⟩
  intro p hp deep
  let ρ:=Real.exp (-(l p).1)
  have ex: -(l p).1<Real.log r:=by
    dsimp only [cut] at deep
    linarith only [le_max_right b (-Real.log r),deep]
  have ρr:ρ<r:=(Real.exp_lt_exp.mpr ex).trans_eq (Real.exp_log rp)
  have coord:(l p).1= -Real.log ρ:=by dsimp only [ρ];rw [Real.log_exp];ring
  obtain ⟨fp,small⟩:=good ρ ⟨Real.exp_pos _,ρr⟩ p hp coord
  let v:=c30rNativeHeight H w p
  let Nb:=c30rTod6UncutZeroUnitBaseKillingLapse D Q p v
  have final:|Nb|≤ε/16:=le_of_tendsto (lim p hp).abs small
  have field:c30rOriginalF H (c30rLocalGraphInSpacetime D p (fun _=>0) (c30rModelCenter H p))≤1/2:=by
    change c30rOriginalF H (c30rSourceRoom D p (c30rBaseOrigin H p))≤1/2
    rw [c30rStationaryBaseEventReallyZero D p]
    exact fp
  obtain ⟨_,_,_,_,_,_,trueN,_,price⟩:=
    c30rTod6_a_true_small_norm_reading_on_any_height_of_the_same_original_orbit_pays_the_true_final_lifted_lapse_from_the_uncut_base_unit_lapse
      D Q p v (fun _=>0) (c30rSmoothOrbitHeightIsDifferentiableInItsOwnChart H w smooth p) field (law p hp)
  intro a
  have paid:|c30rScaledPhysicalLapse 0 a.2.1 a.2.2|≤8*|Nb|:=by
    exact (congrArg abs trueN.symm).le.trans price
  linarith only [paid,final,ep]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_original_uncut_zero_graph_owns_its_unit_base_normal_and_its_unscaled_Killing_lapse_is_exactly_the_full_native_jet_read
#print axioms EMClassification.Tod4.c30rTod6_the_actual_retained_native_filling_pressures_converge_to_the_unit_base_normal_of_one_global_uncut_horizontal_section_along_its_same_full_first_jet_diagonal
#print axioms EMClassification.Tod4.c30rTod6_the_original_Ernst_factor_has_one_explicit_lower_bound_on_all_closed_parameters_at_every_true_event_of_small_old_stationary_norm
#print axioms EMClassification.Tod4.c30rTod6_a_true_small_norm_reading_on_any_height_of_the_same_original_orbit_pays_the_true_final_lifted_lapse_from_the_uncut_base_unit_lapse
#print axioms EMClassification.Tod4.c30rTod6_all_sufficiently_small_measured_original_spheres_force_uniform_decay_of_the_actual_horizontal_lapse_of_the_same_final_zero_section_along_its_whole_counted_log_tail

#print axioms EMClassification.Tod4.c30rTod6_the_true_final_lifted_unit_normal_has_physical_Killing_lapse_exactly_the_same_uncut_base_lapse_divided_by_the_original_Ernst_factor
#print axioms EMClassification.Tod4.c30rTod6_the_genuine_measured_Ernst_lower_price_on_the_same_original_small_spheres_transfers_their_uncut_base_lapse_to_the_registered_horizontal_inner_trace

#print axioms EMClassification.Tod4.c30rTod6_the_same_genuine_nonzero_null_rulers_and_continuous_angular_receivers_pay_one_original_Ernst_lower_price_before_all_small_radii_parameters_and_late_heights

#print axioms EMClassification.Tod4.c30rTod6_every_real_ordinary_gaussian_clock_in_either_hand_pays_one_unscaled_Ernst_lower_price_on_its_actual_whole_marked_log_tail

#print axioms EMClassification.Tod4.c30rTod6_both_types_of_actual_mixed_positive_ends_pay_one_original_Ernst_lower_price_on_their_whole_marked_log_tails_in_the_same_physical_receipt
