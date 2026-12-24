import C30RTod6TheBareOriginalExteriorPaysTheInnerAndOuterObserverRoomsOfItsWholeShrinkingSharpFamilyOnTheIdenticalOneOldSolvedClockAndActualCap
import C30RSeatSpin.OriginalPhysicalTheTwoActualInnerMaterialClocksPayTheirOwnAbsoluteNativeAngles
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric ContinuousLinearMap TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel
local notation "Ω"=>(ℝ×ℝ)
local notation "I₂"=>𝓘(ℝ,Ω)
local notation "PC"=>(RModel.prod I₂)
universe uM
variable {M:Type uM}{S I J:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 [ChartedSpace E M][IsManifold STModel ∞ M][TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}[Fintype I]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Q"=>C30RBase H
open ClassificationInput WedgeEdge
variable {Z₀:Type*}[TopologicalSpace Z₀][CompactSpace Z₀]

section OriginalFiniteAffineCenter
local instance c30rTod6CoupledRimOrbitChart : ChartedSpace V Q:=H.actualOrbitChartedSpace
local instance c30rTod6CoupledRimOrbitSmooth : IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
/-- At a retained original orbit the same measured *physical* affine pressure
is already the native zero-comparison pressure. No assertion that a receding
compact switch still lies at a fixed radius is used. -/
private theorem sameGenuinePositiveChartSuppliesNativeCenterPressure6
    {D:Type*}[TopologicalSpace D](N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A)(P:OpenPartialHomeomorph Q D)
    (s:ℝ)(p:Q)
    (mark:A.chart (P p) (P p)=extChartAt CutModel p p)
    (field:(F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (0,extChartAt CutModel p p))=
       c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (0,extChartAt CutModel p p)))
    (positive:0<graphActualClockSquare (c30rGSharpFromOriginal N Qe p s) (axisRead 0)
      (c30rTod5OriginalLiftAt H p p 0)):
    0<actualFillingCenteredNativePressure A (F.nativeSharp s) 0 (P p) ((fun _=>0)∘(A.chart (P p)).symm):=by
  apply c30rTod2_the_original_temporal_slot_at_one_true_native_center_pays_its_literal_zero_height_pressure A F s (P p)
  have m: F.G s (P p) (A.chart (P p) (P p))=
        c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (0,extChartAt CutModel p p)):=by
    rw [mark,←F.nativeSharpReadsAllOriginalMetricSlots s 0 (P p) (extChartAt CutModel p p)]
    simpa only [ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply] using field
  rw [m]
  rw [c30rTod5_the_actual_affine_time_covector_has_exactly_the_negative_inverse_time_slot_of_its_written_physical_metric] at positive
  exact neg_pos.mp positive

end OriginalFiniteAffineCenter

/-- At every sufficiently small fixed physical radius the same positive-gravity
sphere pays a single late index for both observations, uniformly over its
entire original angular cut. Each filling keeps its actual lower parameter
bound and its genuinely retained positive-sheet embedding. -/
theorem c30rTod6_each_original_positive_marked_sphere_pays_both_its_base_lapse_and_its_affine_native_angle_together_on_the_one_shrinking_sequence_without_an_angularly_dependent_late_index
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(a:I→ℝ)
 (targets:∀i,(e i).target=Ioi (a i)×ˢ(univ:Set (Y i)))
 (disj:Pairwise (fun i j=>Disjoint (e i).source (e j).source))
 (i:I)[CompactSpace (Y i)][Nonempty (Y i)][ChartedSpace Ω (Y i)][IsManifold I₂ ∞ (Y i)](l κ:ℝ)(kp:0<κ)
 (X₀:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))(phase:C30RTod5ActualCommonCapAngularPhase X₀)
 (travel:C30RTod5ActualOldInnerPhysicalTravel N (e i) l κ X₀ phase)
 (P₀:StationaryFlow (Y i))
 (physical:C30RTod6TheRegisteredRindlerEndSuppliesItsWholePhysicalFixedSphereMeridiansOnTheActualNativeOrbitClock N Qe (e i) P₀ phase.action phase.ang κ l)
 (mark:Y i≃ₜZ₀)(θ:Z₀→OpenPartialHomeomorph Z₀ Ω)(Xw:Z₀→E→M)(near:Z₀→Set Z₀)
 (eligible:∀z,near z⊆(θ z).source)(act:StationaryFlow (Y i))(μ ν σ:ℝ)(sig:σ^2=1)
 (raw:∀x∈H.outside,c30rOriginalF H x<1):
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 ContMDiffOn PC CutModel ∞ (e i).symm (e i).target →
 (∃ra>0,∀ρ∈Ioo (0:ℝ) ra,∀p∈(e i).source,(e i p).1= -Real.log ρ→∀v∈Icc (0:ℝ) 1,
   0<graphActualClockSquare (c30rGSharpFromOriginal N Qe p v) (axisRead 0) (c30rTod5OriginalLiftAt H p p 0)) →
 ∀b₀ B η:ℝ,0≤B→0<η→
 ∀(b c:ℕ→I→ℝ)(outer:I→Bool)(φ:ℕ→I→ℝ→ℝ),
 Tendsto (fun n=>b n i) atTop atTop→
 (∀n k,b n k+1+Real.log 8<c n k)→(∀n k,StrictAnti (φ n k))→(∀n k,φ n k (b n k)=1)→
 C30RTod6TheTrueWholePositiveRimMeasuresItsOwnActualRegisteredNativeRootAndMaterialClockOnACommonFiniteCover J N Qe e i mark θ Xw near act κ μ ν B b₀ σ (fun n=>b n i)→
 ∃r>0,∃m≥0,
 ∀(X:∀n,C30RTod5SamePhysicalCutRadius e (c n) (φ n))(L:ℕ→((ℝ×Ω)≃L[ℝ]V))
 (A:∀n,ActualFillingOriginalInteriorAndTerminalCharts ((X n).radius∘(Subtype.val:c30rTod5SameOriginalCut e (c n)→Q)) Q J Ω)
 (R:∀n,C30RTod5ActualSameTruncationShellRoster (A n) (L n) I)(δ:ℕ→ℝ),(∀n,0≤δ n)→
 ∀(W:∀n,C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe (A n) (L n) (R n) (Icc (δ n) 1))
 (old:ℕ→Bool×Q)(terminal:ℕ→J)(base:∀n,c30rTod5SameOriginalCut e (c n)),
 (∀n k,(R n).side k=Subtype.val ⁻¹' (e k).source)→
 (∀n k,let gap:=(c30rTod5PhysicalDepthGap (outer k) (c n k) (b n k))⁻¹
       let eps:=c30rTod5OriginalRatioScale (outer k) (c n k)
       (R n).hi k=gap*(if outer k then 2*eps else 3*eps/4))→
 let K:=fun n=>c30rTod5SameOriginalCut e (c n)
 let d:=fun n=>(X n).radius∘(Subtype.val:K n→Q)
 let D:=fun n=>ActualFillingDouble (d n)
 let C:=fun n=>(A n).closedWrittenDoubleCover.repackNative (L n)
 letI(n:ℕ):ChartedSpace V (D n):=(C n).sameChartedSpace (d n)
 letI(n:ℕ):IsManifold CutModel ∞ (D n):=(C n).sameDoubleIsManifold (d n)
 let Z:=fun n=>(W n).actualWholePhysicalFill (old n) (terminal n)
 ∀[∀n,T2Space (D n)][∀n,PreconnectedSpace (D n)][∀n,MeasurableSpace (D n)][∀n,BorelSpace (D n)]
   [∀n,Nonempty (D n)][∀n,SecondCountableTopology (D n)][∀n,CompactSpace (D n)]
 (A':∀n,ActualSpatialMetricAtlas (D n))(F:∀n,C30RTod5ActualSameFillingSharpFamily (A' n))
 (j:∀n,D n→C30RTod5SignedFillIndex H J),
 (∀n x,(A' n).chart x=(C n).chart (j n x))→(∀n (p:K n),0<d n p→j n (actualFillingDoubleIncl (d n) true p)=.inl (true,p.val))→
 (∀n s,s∈Icc (δ n) 1→∀x y,(F n).G s x y=(Z n).actualTensor s (j n x) y)→
 ∀(he:∀n p,ContMDiffOn 𝓘(ℝ,V) CutModel ∞ ((A' n).chart p).symm ((A' n).chart p).target),
 ∀(s:ℕ→ℝ)(ref:∀n,D n)(u:∀n,D n→ᵇℝ),(∀n,s n∈Icc (δ n) 1)→
 ∀(sol:∀n,C30RTod5ActualNormalizedSharpZero (F n) (ref n) (s n) (u n)),
 (∀n p z,z∈((A' n).chart p).target→∃L':E≃L[ℝ]E,∀v w,actualFillingPair4 ((F n).G (s n) p z) v w=graphMinkowskiPair (L' v) (L' w))→
 (∀n (v:D n),v.val.2.val∈(e i).source ∧ b₀≤(e i v.val.2.val).1→|u n v|≤B)→
 ∀(P:∀n,OpenPartialHomeomorph Q (D n)),
 (∀n,(P n).source={q:Q|∀t,q∈(e t).source→(e t q).1<b n t})→
 (∀n q (_:q∈(P n).source),∃inK:q∈K n,(P n) q=actualFillingDoubleIncl (d n) true ⟨q,inK⟩)→
 (∀n p, p∈(P n).source→ (A' n).chart ((P n) p) ((P n) p)=extChartAt CutModel p p ∧
    ((F n).nativeSharp (s n)).metricAt 0 ((P n) p) (actualAxisRepack.symm (0,extChartAt CutModel p p))=
       c30rGSharpFromOriginal N Qe p (s n) (actualAxisRepack.symm (0,extChartAt CutModel p p)))→
 let uc:∀n (x:D n),ContDiffOn ℝ 2 (u n∘((A' n).chart x).symm) ((A' n).chart x).target:=
   fun n x=>(contMDiffOn_iff_contDiffOn.mp ((sol n).1.comp_contMDiffOn (he n x))).of_le (by simp)
 let reg:=fun n=>((F n).nativeSharp (s n)).registerSameHeight 0 (u n) (uc n) (sol n).2.2.1
 let Nb:=fun (n:ℕ)(p:Q)=>(c30rTod2OriginalStationaryComparisonL N Qe (s n) ((P n).symm (P n p)))^(1/3:ℝ)/
   Real.sqrt (actualFillingCenteredNativePressure (A' n) ((F n).nativeSharp (s n)) 0 (P n p) (u n∘((A' n).chart (P n p)).symm))
 ∀ρ∈Ioo (0:ℝ) r,∀ᶠn in atTop,∀p∈(e i).source,(e i p).1= -Real.log ρ→
   |Nb n p|≤η ∧ |(reg n).writtenFixedComparisonAngle (fun _=>0) (P n p) ((A' n).chart (P n p) (P n p))|≤m:=by
  classical
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro es affine b₀ B η bp ηp b c outer φ grows late anti one material
  obtain ⟨ar,arp,cov⟩:=affine
  obtain ⟨δ₁,p₁,_,basePrice⟩:=c30rTod6CompatibleAllBandProofLA3
    (Y:=Y) (J:=J) N Qe e a targets disj i l κ kp X₀ phase travel P₀ physical raw es b₀ B η 1 bp ηp zero_lt_one
  obtain ⟨m,mp,δ₂,p₂,anglePrice⟩:=
    c30rTod2_the_same_positive_material_meridian_pays_its_one_original_native_absolute_affine_angle
      J N Qe e i mark θ Xw near eligible act κ μ ν B b₀ σ sig (fun n=>b n i) material
  refine ⟨min (min δ₁ δ₂) (min ar (Real.exp (-a i))),lt_min (lt_min p₁ p₂) (lt_min arp (Real.exp_pos _)),m,zero_le_one.trans mp,?_⟩
  intro X L A R δ dp W old terminal base side scale K d D C Z
  letI(n:ℕ):ChartedSpace V (D n):=(C n).sameChartedSpace (d n)
  letI(n:ℕ):IsManifold CutModel ∞ (D n):=(C n).sameDoubleIsManifold (d n)
  intro _ _ _ _ _ _ _ A' F j charts tags eqn he s ref u sr sol lor bounds P domain inc fields uc reg Nb ρ hr
  have hcrit:ρ<min δ₁ δ₂:=hr.2.trans_le (min_le_left _ _)
  have ha:ρ<min ar (Real.exp (-a i)):=hr.2.trans_le (min_le_right _ _)
  have realDepth:a i < -Real.log ρ:=by
    have above:=(Real.log_lt_iff_lt_exp hr.1).mpr (ha.trans_le (min_le_right _ _))
    linarith only [above]
  obtain ⟨nl,price⟩:=basePrice b c outer φ grows late anti one X L A R δ dp W old terminal base side scale
    A' F j charts tags eqn he (fun _=>Unit) (fun _=>()) (fun n _=>s n) (fun n _=>ref n) (fun n _=>u n)
    (fun n _=>sr n) (fun n _=>sol n) (fun n _=>lor n) (fun n _=>bounds n)
    ρ ⟨hr.1,hcrit.le.trans (min_le_left _ _)⟩
  obtain ⟨na,each⟩:=anglePrice ρ ⟨hr.1,hcrit.le.trans (min_le_right _ _)⟩
  filter_upwards [eventually_ge_atTop nl,eventually_ge_atTop na,grows.eventually (eventually_gt_atTop (-Real.log ρ))] with n nL nA above p ps depth
  have kept(q:Q)(qs:q∈(e i).source)(qd:(e i q).1= -Real.log ρ):q∈(P n).source:=by
    rw [domain n]
    intro k qk
    by_cases same:k=i
    · subst k;simpa only [qd] using above
    · exact ((Set.disjoint_left.mp (disj same)) qk qs).elim
  have pp:p∈(P n).source:=kept p ps depth
  have actualAffine(w:Y i)(hit:(e i).symm (-Real.log ρ,w)∈K n):
     let node:=actualFillingDoubleIncl (d n) true ⟨(e i).symm (-Real.log ρ,w),hit⟩
     0<actualFillingCenteredNativePressure (A' n) ((F n).nativeSharp (s n)) 0 node ((fun _=>0)∘((A' n).chart node).symm):=by
    let q:Q:=(e i).symm (-Real.log ρ,w)
    have qt:(-Real.log ρ,w)∈(e i).target:=by rw [targets i];exact ⟨realDepth,mem_univ w⟩
    have qs:q∈(e i).source:=(e i).map_target qt
    have qd:(e i q).1= -Real.log ρ:=congrArg Prod.fst ((e i).right_inv qt)
    have onPage:=kept q qs qd
    have atQ:=fields n q onPage
    have pos:=sameGenuinePositiveChartSuppliesNativeCenterPressure6 N Qe (A' n) (F n) (P n) (s n) q
       atQ.1 atQ.2 (cov ρ ⟨hr.1,ha.trans_le (min_le_left _ _)⟩ q qs qd (s n) ⟨(dp n).trans (sr n).1,(sr n).2⟩)
    obtain ⟨qIn,place⟩:=inc n q onPage
    rw [place] at pos
    exact pos
  let y:Y i:=(e i p).2
  have address:(e i).symm (-Real.log ρ,y)=p:=by rw [←depth];exact (e i).left_inv ps
  obtain ⟨hp,lPrice⟩:=price n nL () y
  obtain ⟨hu,aPrice⟩:=each n nA (b n) (c n) outer (φ n) rfl (late n) (anti n) (one n)
    (X n) (L n) (A n) (R n) (Icc (δ n) 1) (W n) (old n) (terminal n) (base n)
    (side n) (scale n) (A' n) (F n) (j n) (charts n) (tags n) (eqn n) (he n) (s n) (sr n)
    ⟨(dp n).trans (sr n).1,(sr n).2⟩ (ref n) (u n) (sol n) (lor n) (bounds n) actualAffine y
  obtain ⟨pK,entry⟩:=inc n p pp
  have sameNode(h:(e i).symm (-Real.log ρ,y)∈K n):
      actualFillingDoubleIncl (d n) true ⟨(e i).symm (-Real.log ρ,y),h⟩=(P n) p:=by
    rw [entry]
    exact congrArg (actualFillingDoubleIncl (d n) true) (Subtype.ext address)
  let priceOn(q:Q)(x:D n):ℝ:=(c30rTod2OriginalStationaryComparisonL N Qe (s n) q)^(1/3:ℝ)/
       Real.sqrt (actualFillingCenteredNativePressure (A' n) ((F n).nativeSharp (s n)) 0 x (u n∘((A' n).chart x).symm))
  let angleOn(x:D n):ℝ:=|(reg n).writtenFixedComparisonAngle (fun _=>0) x ((A' n).chart x x)|
  constructor
  · change |priceOn ((P n).symm ((P n) p)) ((P n) p)|≤η
    rw [(P n).left_inv pp]
    have atNative:|priceOn ((e i).symm (-Real.log ρ,y)) (actualFillingDoubleIncl (d n) true ⟨_,hp⟩)|<η:=lPrice
    exact (congrArg₂ (fun q x=>|priceOn q x|) address (sameNode hp)).symm.trans_le atNative.le
  · exact (congrArg angleOn (sameNode hu)).symm.trans_le aPrice

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_each_original_positive_marked_sphere_pays_both_its_base_lapse_and_its_affine_native_angle_together_on_the_one_shrinking_sequence_without_an_angularly_dependent_late_index
