import C30RSeatSpin.OriginalPhysicalTheSameReadyPhaseRecordConsumesItsOwnNativeRimMeasurementsR9
import C30RSeatSpin.OriginalPhysicalTheSameActualDegenerateBandRootsPayAllFiniteSpheresWithOneOpenRetainedBufferR3
import C30RTod6TheSameNondegenerateMeasuredSpherePaysBothUniformNativePricesOnEveryPositiveBandOfItsActualChangingCofinalFillings
import C30RTod5TheActualUnitHarmonicEndSuppliesBothNativeOuterScalarLimitsOnEveryOriginalLogarithmicSphereR2

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Matrix ContinuousLinearMap MeasureTheory
open C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.Recovery Tod3.StationaryPrimitive Tod3.SpinClifford
open Tod3.SpinObstruction.C30RSeatSpin
open scoped ContDiff Topology Manifold NNReal BoundedContinuousFunction BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "SM" => SpaceModel
local notation "ST" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace ST M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SM S][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]


section LocalReadyMeasurements
variable {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H
local instance c30rTod2ExactPhaseMeasurementsOwnOrbitChart : ChartedSpace SM Q := H.actualOrbitChartedSpace
local instance c30rTod2ExactPhaseMeasurementsOwnOrbitManifold : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold


section PhysicalRadiusIdentities
variable {I:Type*}[Fintype I][Fintype (Option I)]{Y:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
local notation "Ix" => Option I
local notation "YA" => C30RTod5SharpRimAngle Y
local notation "NV" => (C30RTod5SharpRimVectorModel (I:=I))

theorem c30rTod2_the_literal_old_log_depth_of_the_same_cut_tends_to_top
    (C:ActualGraphNativeLogClockCollars Q Ix)(Bk:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (m:Ix→ℝ)(start:ℕ)(i:Ix):
    Tendsto (fun n:ℕ=>max (C.start i) (max (Bk.base i) (m i))+((start+n:ℕ):ℝ)+1) atTop atTop:=by
  apply tendsto_atTop.mpr
  intro r
  let a:=max (C.start i) (max (Bk.base i) (m i))
  obtain ⟨j,hj⟩:=exists_nat_gt (r-a-1)
  filter_upwards [eventually_ge_atTop j] with n nn
  have le:(j:ℝ)≤((start+n:ℕ):ℝ):=by exact_mod_cast nn.trans (Nat.le_add_left n start)
  change r≤a+((start+n:ℕ):ℝ)+1
  linarith only [hj,le]

/-- The genuine harmonic logarithmic radius and its zero time scalar on the
very outer marks of the original cofinal roster. -/
theorem c30rTod2_the_actual_original_harmonic_marks_measure_their_own_radius_and_positive_killing_weight
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(unit:N.a=1)
    (k:OpenPartialHomeomorph Q SM)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (r:ℝ)(rp:0<r)(AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r)
    (rad:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q)
    (T:M→ℝ)(Ts:ContMDiffOn STModel RModel ∞ T H.outside)
    (tr:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (Bk:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (src:(Bk.log none).source=eAF.source)(wr:∀q,Bk.log none q=((eAF q).1,ULift.up (eAF q).2)):
    ∃floor:ℝ,∀c>floor,∀q∈(Bk.log none).source,(Bk.log none q).1=c→
       ‖k q‖=Real.exp c ∧ (1/2:ℝ)≤c30rOriginalF H (N.product (0,q)).val:=by
  obtain ⟨f,more⟩:=c30rTod5_the_same_true_unit_harmonic_end_supplies_both_original_outer_scalar_prices_on_each_whole_logarithmic_sphere
     N Qe unit k eAF r rp AF rad T Ts tr (1/2) (by norm_num)
  refine ⟨f,?_⟩
  intro c hc q qs col
  have qE:q∈eAF.source:=src ▸ qs
  have phy:(eAF q).1=c:=(congrArg Prod.fst (wr q)).symm.trans col
  obtain ⟨_,_,_,_,_,ks,_,_,_⟩:=AF
  have positive:0<‖k q‖:=by
    have eq:=qE
    rw [ks] at eq
    exact rp.trans eq.2
  have measured:‖k q‖=Real.exp c:=by rw [←phy,(rad q qE).1,Real.exp_log positive]
  have field:=more c hc.le (eAF q).2
  have back:eAF.symm (c,(eAF q).2)=q:=by
    rw [←phy,Prod.mk.eta,eAF.left_inv qE]
  exact ⟨measured,by simpa only [back,show 1-(1/2:ℝ)=1/2 by norm_num] using field.1⟩

/-- An actual fixed extreme-ratio strip lies on the same uncut retained
page of every sufficiently late stage. The assertion does not refer to
any roots or to the deformation parameter. -/
theorem c30rTod2_the_same_physical_fixed_extreme_buffer_is_retained_eventually_for_every_existing_root
    (e:∀i:Ix,OpenPartialHomeomorph Q (ℝ×YA i))
    (separate:Pairwise (Disjoint on (fun i=>(e i).source)))
    (i:I)(low b:ℝ)(target:(e (some i)).target=Ioi low×ˢ(univ:Set (YA (some i))))
    (E:ℕ→Type*)[∀n,TopologicalSpace (E n)](P:∀n,OpenPartialHomeomorph Q (E n))
    (cuts:ℕ→Ix→ℝ)(deep:Tendsto (fun n=>cuts n (some i)) atTop atTop)
    (source:∀n,(P n).source={q:Q|∀j,q∈(e j).source→(e j q).1<cuts n j}):
    ∀ρ∈Ioo (0:ℝ) (min (Real.exp (-b)) (Real.exp (-low))/5),
       ∀ᶠ n in atTop,∀d∈c30rTod5TrueExtremeFixedScaleLogWindow ρ,∀y:Y i,
          (d,y)∈(e (some i)).target ∧ (e (some i)).symm (d,y)∈(P n).source:=by
  intro ρ hρ
  have bl:5*ρ<Real.exp (-low):=by
    have h:=((lt_div_iff₀ (by norm_num:(0:ℝ)<5)).mp hρ.2).trans_le (min_le_right _ _)
    simpa only [mul_comm] using h
  have l:low< -Real.log (5*ρ):=by
    have h:=Real.log_lt_log (mul_pos (by norm_num:(0:ℝ)<5) hρ.1) bl
    rw [Real.log_exp] at h
    linarith
  filter_upwards [tendsto_atTop.mp deep (-Real.log (ρ/5))] with n nn
  intro d dd y
  have tar:(d,y)∈(e (some i)).target:=by rw [target];exact ⟨l.trans dd.1,mem_univ _⟩
  let q:Q:=(e (some i)).symm (d,y)
  have qE:q∈(e (some i)).source:=(e (some i)).map_target tar
  refine ⟨tar,?_⟩
  rw [source n]
  intro j hq
  have E:j=some i:=by by_contra ne;exact Set.disjoint_left.mp (separate ne) hq qE
  subst j
  rw [(e (some i)).right_inv tar]
  exact dd.2.trans_le nn

end PhysicalRadiusIdentities



section ActualFiniteRootLapseAndAngle
variable {I:Type*}[Fintype I][Fintype (Option I)]{Y:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
local notation "Ix" => Option I
local notation "YA" => C30RTod5SharpRimAngle Y
local notation "NV" => (C30RTod5SharpRimVectorModel (I:=I))

set_option maxHeartbeats 0 in
theorem c30rTod2_the_genuine_positive_physical_circle_pays_both_observations_on_its_same_fixed_band_phase_stages
    [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (Bk:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (L:(ℝ×Ω)≃L[ℝ]SM)(δ:ℝ)(dp:0≤δ)(old:Bool×Q)(term:Sigma YA)(κ:I→ℝ)
    (G':letI : ∀j:Ix,ChartedSpace (NV j) (YA j):=Bk.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=NV) YA)
    (b c:ℕ→Ix→ℝ)(h:Ix→ℝ)(q₀:Q)(Tcore:ℝ)
    (S:∀n,C30RTod2ReadyActualPhase N Qe Bk L δ old term κ G' (b n) (c n) h q₀ Tcore)
    (i:I)[Nonempty (Y i)](ki:0<κ i)
    (ln bref Bound η:ℝ)(bound:0≤Bound)(ηp:0<η)
    (raw:∀p∈H.outside,c30rOriginalF H p<1)
    (sep:Pairwise (fun j l=>Disjoint (Bk.log j).source (Bk.log l).source))
    (grows:Tendsto (fun n=>b n (some i)) atTop atTop)
    {Z:Type*}[TopologicalSpace Z][CompactSpace Z]
    (mark:Y i≃ₜZ)(θ:Z→OpenPartialHomeomorph Z Ω)(Xw:Z→ST→M)(near:Z→Set Z)
    (eligible:∀a,near a⊆(θ a).source)(acting:StationaryFlow (Y i))(μ ν σ:ℝ)(sig:σ^2=1)
    (measured:C30RTod6TheTrueWholePositiveRimMeasuresItsOwnActualRegisteredNativeRootAndMaterialClockOnACommonFiniteCover
       (Sigma YA) N Qe Bk.log (some i) mark θ Xw near acting (κ i) μ ν Bound bref σ (fun n=>b n (some i)))
    (affine:∃width>0,∀ρ∈Ioo (0:ℝ) width,∀p∈(Bk.log (some i)).source,(Bk.log (some i) p).1= -Real.log ρ→
      ∀s∈Icc (0:ℝ) 1,0<graphActualClockSquare (c30rGSharpFromOriginal N Qe p s) (axisRead 0) (c30rTod5OriginalLiftAt H p p 0)):
    letI : ChartedSpace Ω (Y i):=Bk.ch (some i)
    letI : ChartedSpace Ω (YA (some i)):=Bk.ch (some i)
    ∀(angMan:IsManifold I₂ ∞ (YA (some i))),
    ∀(X₀:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))(phase:C30RTod5ActualCommonCapAngularPhase X₀),
    letI : IsManifold I₂ ∞ (YA (some i)):=angMan
    ∀(travel:C30RTod5ActualOldInnerPhysicalTravel N (Bk.log (some i)) ln (κ i) X₀ phase)
      (P₀:StationaryFlow (Y i)),
      C30RTod6TheRegisteredRindlerEndSuppliesItsWholePhysicalFixedSphereMeridiansOnTheActualNativeOrbitClock
        N Qe (Bk.log (some i)) P₀ phase.action phase.ang (κ i) ln→
    let K:=fun n=>c30rTod2ReadyActualPhaseCut Bk (c n)
    let d:=fun n=>(S n).X.radius∘(Subtype.val:K n→Q)
    let E:=fun n=>ActualFillingDouble (d n)
    let Cn:=fun n=>(S n).A.closedWrittenDoubleCover.repackNative L
    let x₀:=fun n=>actualFillingDoubleIncl (d n) true ⟨q₀,(S n).reference⟩
    letI(n:ℕ):ChartedSpace SM (E n):=(Cn n).sameChartedSpace (d n)
    letI(n:ℕ):IsManifold CutModel ∞ (E n):=(Cn n).sameDoubleIsManifold (d n)
    let Pr:=fun n r (u:E n→ᵇℝ)=>C30RTod5ActualNormalizedSharpZero (S n).F (x₀ n) r u
    (∀n r,r∈Icc δ (1:ℝ)→∀u:E n→ᵇℝ,Pr n r u→
      ∀x:E n,x.val.2.val∈(Bk.log (some i)).source ∧ bref≤(Bk.log (some i) x.val.2.val).1→|u x|≤Bound)→
    ∃width>0,∀ρ∈Ioo (0:ℝ) width,∃M≥1,
      ∀he:∀n p,ContMDiffOn 𝓘(ℝ,SM) CutModel ∞ ((S n).A'.chart p).symm ((S n).A'.chart p).target,
      ∀(s:ℕ→ℝ)(u:∀n,E n→ᵇℝ),(∀n,s n∈Icc δ (1:ℝ))→∀z:∀n,Pr n (s n) (u n),
      ∀ᶠ n in atTop,∀p∈(Bk.log (some i)).source,(Bk.log (some i) p).1= -Real.log ρ→
        |c30rTod2NativePhysicalComparisonLapseOnActualStage N Qe (S n).A' (S n).F (S n).P (s n) (u n) ((S n).P p)|≤η ∧
          actualStageZeroAngle (S n).A' (S n).F (x₀ n) (s n) (u n) (z n) (he n) ((S n).P p)≤M:=by
  classical
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  letI : ChartedSpace Ω (Y i):=Bk.ch (some i)
  letI : ChartedSpace Ω (YA (some i)):=Bk.ch (some i)
  intro angMan X₀ phase
  letI : IsManifold I₂ ∞ (YA (some i)):=angMan
  letI : Nonempty (YA (some i)) := show Nonempty (Y i) from inferInstance
  letI : CompactSpace (YA (some i)) := show CompactSpace (Y i) from inferInstance
  intro travel P₀ physical K d E Cn x₀
  letI(n:ℕ):ChartedSpace SM (E n):=(Cn n).sameChartedSpace (d n)
  letI(n:ℕ):IsManifold CutModel ∞ (E n):=(Cn n).sameDoubleIsManifold (d n)
  letI(n:ℕ):CompactSpace (K n):=isCompact_iff_compactSpace.mp (S n).X.compactCut
  letI(n:ℕ):ConnectedSpace (K n):=isConnected_iff_connectedSpace.mp (S n).X.connectedCut
  letI(n:ℕ):ConnectedSpace (E n):=actualFillingDouble_connected (d n) (S n).A.dcont (S n).X.nonemptyRim
  letI(n:ℕ):CompactSpace (E n):=actualFillingDouble_compact (d n) (S n).A.dcont
  letI(n:ℕ):T2Space (E n):=inferInstance
  letI(n:ℕ):SecondCountableTopology (E n):=inferInstance
  letI(n:ℕ):PseudoMetricSpace (E n):=TopologicalSpace.pseudoMetrizableSpacePseudoMetric (E n)
  letI(n:ℕ):MeasurableSpace (E n):=borel (E n)
  letI(n:ℕ):BorelSpace (E n):=⟨rfl⟩
  letI(n:ℕ):Nonempty (E n):=⟨x₀ n⟩
  intro Pr deepHeight
  obtain ⟨w,wp,m,mp,paid⟩:=
    c30rTod6_each_original_positive_marked_sphere_pays_both_its_base_lapse_and_its_affine_native_angle_together_on_the_one_shrinking_sequence_without_an_angularly_dependent_late_index
      (Y:=YA) (J:=Sigma YA) N Qe Bk.log Bk.base Bk.target sep (some i) ln (κ i) ki X₀ phase travel P₀ physical mark θ Xw near eligible acting μ ν σ sig raw
      (Bk.invSmooth (some i)) affine bref Bound η bound ηp b c c30rTod5IsOriginalAFLabel
      (fun n=>(S n).φ) grows (fun n=>(S n).Cstart) (fun n j=>((S n).radial j).2.1)
      (fun n j=>((S n).radial j).2.2.2.1) measured
  refine ⟨w,wp,fun ρ hρ=>⟨max 1 m,le_max_left _ _,?_⟩⟩
  intro he s u ss z
  have price:=paid (fun n=>(S n).X) (fun _=>L) (fun n=>(S n).A) (fun n=>(S n).R)
    (fun _=>δ) (fun _=>dp) (fun n=>(S n).W) (fun _=>old) (fun _=>term) (fun n=>⟨q₀,(S n).reference⟩)
    (fun n=>(S n).sides) (fun n j=>((S n).scales j).2.1)
    (fun n=>(S n).A') (fun n=>(S n).F) (fun n=>(S n).j)
    (fun n=>(S n).frameTag) (fun n q=> (S n).coreTag q true) (fun n=>(S n).readAll) he
    s x₀ u ss z (fun n=>(S n).lor (s n) (ss n)) (fun n=>deepHeight n (s n) (ss n) (u n) (z n))
    (fun n=>(S n).P) (fun n=>(S n).source)
    (fun n q qs=>⟨(S n).ret qs,((S n).incl q qs).1⟩)
    (fun n p hp=>let r:=(S n).reg p hp p hp (mem_extChartAt_source p);⟨r.2.1,r.2.2 (s n) (ss n) 0⟩) ρ hρ
  filter_upwards [price] with n bounds
  intro p ps eq
  exact ⟨(bounds p ps eq).1,(bounds p ps eq).2.trans (le_max_right _ _)⟩

end ActualFiniteRootLapseAndAngle


end LocalReadyMeasurements

end

end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_literal_old_log_depth_of_the_same_cut_tends_to_top
#print axioms EMClassification.Tod4.c30rTod2_the_actual_original_harmonic_marks_measure_their_own_radius_and_positive_killing_weight
#print axioms EMClassification.Tod4.c30rTod2_the_same_physical_fixed_extreme_buffer_is_retained_eventually_for_every_existing_root
#print axioms EMClassification.Tod4.c30rTod2_the_genuine_positive_physical_circle_pays_both_observations_on_its_same_fixed_band_phase_stages
