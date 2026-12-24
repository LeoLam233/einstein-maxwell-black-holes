import C30RSeatSpin.OriginalPhysicalAllActualFiniteRoomsMakeOneOriginalAttachedSignedCrossingAtlasR2
import C30RSeatSpin.OriginalPhysicalTheActualPositivePageSignsOfTheSameFiniteLimitRoomsBuildTheWholeOriginalSpinDoubleWithoutACommonRadialScale
import C30RSeatSpin.OriginalPhysicalTheSameFiniteDoubleReceivesItsWholeMeasuredGaussAndSmoothTestBookWithoutNewFieldsR2
import C30RSeatSpin.OriginalPhysicalEveryActualFiniteCrossingIsSmoothInTheSameMeasuredSpinManifoldNotOnlyTheRoomChosenAtItsCenter
import C30RSeatSpin.OriginalPhysicalTheSameMeasuredSpinCoframeFixesTheActualInwardCyclicHandAcrossTheFiniteComparisonChartR2

/-! Measured geometry, exact original positive Gauss data, and the
actual Spin lift on the very same finite reflector. Each true crossing
is a smooth chart in both directions even when a different chart is
used as the native center. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Filter Matrix TopologicalSpace MeasureTheory
open Tod4 SpinEnd SpinClifford SpinWeak Recovery StationaryRicci StationaryTransform RestHarmonic ChartCovariance PairedGeometry
open Tod3.SpinObstruction Tod3.SpinObstruction.C30RSeatSpin Tod3.SpinEnd.C30RSeatSpin EMClassification.C30RSeatEnds
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "ax" => EMClassification.Tod3.C30RSeatFlux.originalCylinderAxisCL

variable {M S I S₀:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S] [TopologicalSpace S₀] [T2Space S₀]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12500000 in
theorem c30rTod2_the_same_actual_attached_finite_crossings_own_their_measured_Gauss_Spin_double_and_all_its_native_chart_directions
    [Fintype I] [PreconnectedSpace Q][MeasurableSpace Q][BorelSpace Q][Nonempty Q][SecondCountableTopology Q]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(θ:ℝ)(w:Q→ℝ)
    (Y:I→Type*)[∀i,TopologicalSpace (Y i)]
    (ch:∀i,ChartedSpace Ω (Y i))(e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (T:C30RTod2ActualFinitePhysicalRoomTable N Qe θ w Y ch e)
    (U₀:I→Set S₀)(Uo₀:∀i,IsOpen (U₀ i))(L:I→ℝ)
    (small:∀i,2*T.a i<L i)(sep:Pairwise fun i j=>Disjoint (U₀ i) (U₀ j))
    (orig:∀i,U₀ i≃ₜActualEndUnitSphere×Ico (0:ℝ) (L i))
    (room:∀i,U₀ i≃ₜY i×Ico (0:ℝ) (L i))
    (radius:∀i x,(orig i x).2.val=(room i x).2.val)
    (base:∀i,Y i)
    (cycles:∀i (z:NativeChain (Y i) 1),nativeDel1 (Y i) z=0→∃v:NativeChain (Y i) 2,nativeDel2 (Y i) v=z):
    let b:=actualSpinOriginalFiniteCompactBoundaryHeight U₀ L T.a orig
    let X:=ActualSpinCompactHeightDouble b
    let r:=actualSpinSignedCompactHeightDouble b
    let ρ:=actualSpinTrueCompactHeightDoubleReflection b
    let U:Set X:={x|0<r x}
    let Uo:IsOpen U:=isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let σ:Q→H.actualOutsideOpen:=fun q=>N.product (w q,q)
    let κ:Q→M:=fun q=>(σ q).val
    let g:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ
    ∀ [SecondCountableTopology X]
      (bc:Continuous b)(bn:∀x,0≤b x)(compact:IsCompact {x:S₀|b x=0})
      (pr:X→S₀)(old:Q→S₀)
      (B:C30RTod2TheActualFullFiniteCrossingAtlas N Qe θ w Y ch e T U Uo ρ r pr old U₀)
      (C:ActualSpatialMetricAtlas Q)(o:RestActualSpatialClosedOrientedTwo C)
      (P:RestActualNativeSection C H.outside)(p₀:Q)
      (F₀:ActualC30RMarkedSpinLift C)(L₀:ActualGenuineWholeTailSpinFrame F₀ (C.chart p₀))
      {t R:Q→ℝ}{E₀ Z₀:RestActualSpatialDivergenceField C}
      (G:ActualUnreflectedPhysicalPairedGeometry t R E₀ Z₀)(G₁:ActualHorizontalPairedFirstGeometry G),
    P.lift=κ →
    (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart p) (C.chart p).source) →
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart p).symm (C.chart p).target) →
    (∀p,SimplyConnectedSpace (C.chart p).source) →
    (∀p y,y∈(C.chart p).target→C.metric p y=P.nativeForm g p y) →
    (∀p y,y∈(C.chart p).target → o.sign p y*o.sign p y=1) →
    (∀p y,y∈(C.chart p).target→F₀.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p (C.chart p p)) (C.metric p y)) →
    (∀p y,y∈(C.chart p).target→∀i j,C.metric p y i j=C.metric p y j i) →
    (∀p y,y∈(C.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric p y) v) →
    (∀p,o.sign p (C.chart p p)=G.sigma p) →
    letI : Nonempty U := B.positivePoints
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    letI : Nonempty X := ⟨(B.π.symm p₀).val⟩
    ∃ (A:ActualSpatialMetricAtlas X)(F:ActualC30RMarkedSpinLift A)(hand:X→ℝ)
      (Fhalf:ActualC30RMarkedSpinLift C)(L' : ActualGenuineWholeTailSpinFrame Fhalf (C.chart p₀))
      (hp : ∀p:U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo B.π C p)
      (hm : ∀p:U,A.metric p.val=C.metric (B.π p)),
      ActualNativeSpatialIsometry A ρ ∧ L'.Q=L₀.Q ∧ Fhalf.lift=F₀.lift ∧
      (∀p y,y∈(C.chart p).target→Fhalf.coframe p y=F₀.coframe p y) ∧
      (∀p:U,F.coframe p.val=Fhalf.coframe (B.π p)) ∧
      (∀p:U,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans
        (actualSpinOriginalChartInThePositiveHalf U Uo B.π C p) ∧ A.metric (ρ p.val)=C.metric (B.π p)) ∧
      (∀p:U,hand p.val=G.sigma (B.π p)) ∧
      (∀x,hand x=1∨hand x= -1) ∧
      (∀p y,F.coframe p y=actualPhysicalOrientedSpinCoframe (hand p) (A.metric p y)) ∧
      (∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q)) ∧
      (∀p y,y∈(A.chart p).target→(∀i j,A.metric p y i j=A.metric p y j i) ∧
        ∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v) ∧
      (∀x,x∉U→ρ x∉U→∃j,x∈(B.K j).chart.source ∧ A.chart x=(B.K j).chart ∧ A.metric x=(B.K j).gram) ∧
      letI : ChartedSpace V X := A.actualSamePhysicalChartedSpace
      let t₀:=actualSpinThresholdFromItsOneOriginalGaussBook B.π t
      let scal:=fun x=>actualNativeFullScalarCurvature (A.metric x) (A.chart x x)
      let E':=actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf B.π C hp hm E₀
      let Z':=actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf B.π C hp hm Z₀
      Nonempty (ActualSpinBorelPartition A) ∧ IsManifold CutModel ∞ X ∧
      (∀x,ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart x) (A.chart x).source) ∧
      (∀x,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart x).symm (A.chart x).target) ∧
      (∀φ:X→ℝ,ContMDiff CutModel RModel ∞ φ → restActualSpatialWrittenSmooth A φ) ∧
      A.volume {x:X|r x=0}=0 ∧ IsPreconnected U ∧
      (∀j,ContMDiffOn CutModel CutModel ∞ (B.K j).chart (B.K j).chart.source ∧
        ContMDiffOn CutModel CutModel ∞ (B.K j).chart.symm (B.K j).chart.target) ∧
      (∀p:U,scal p.val=R (B.π p)) ∧
      ∃ (G':ActualUnreflectedPhysicalPairedGeometry (t₀∘Subtype.val) (scal∘Subtype.val) E' Z')
        (G₁':ActualHorizontalPairedFirstGeometry G'),∀p,G'.S p=G.S (B.π p) ∧ G₁'.K p=G₁.K (B.π p):=by
  classical
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro b X r ρ U Uo σ κ g scX bc bn compact pr old B C o P p₀ F₀ L₀ t R E₀ Z₀ G G₁
    pl cf cb cSC cGram oUnit frame sy po center
  letI : Nonempty U := B.positivePoints
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  letI : Nonempty X := ⟨(B.π.symm p₀).val⟩
  have inv(x:X):ρ (ρ x)=x:=Subtype.ext (Prod.ext rfl (neg_neg _))
  let Idx := Σ i,↥(T.marks i)
  have grab(j:Idx):=B.actual j
  have pf(j:Idx):= (grab j).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have pb(j:Idx):= (grab j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have gp(j:Idx)(y:V)(hy:y∈(actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo B.π (B.K j).chart).target):
      (B.K j).gram y=restMassActualNativeSpatialSectionPull (P.lift∘(actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Uo B.π (B.K j).chart).symm) g y:=by
    rw [pl]
    exact (grab j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y hy
  have keeps(j:Idx)(x:X)(hx:x∈(B.K j).chart.source):ρ x∈(B.K j).chart.source:=
    ((grab j).2.2.2.2.2.2.2.2.1 x hx).1
  have flip(j:Idx)(x:X)(hx:x∈(B.K j).chart.source):(B.K j).chart (ρ x)=actualGraphFaceReflect ((B.K j).chart x):=
    ((grab j).2.2.2.2.2.2.2.2.1 x hx).2
  have parity(j:Idx)(x:X)(hx:x∈(B.K j).chart.source):(B.K j).compatibleAt ((B.K j).copy ρ) x:=
    (grab j).2.2.2.2.2.2.2.2.2.2.1 x hx
  obtain ⟨A,F,hand,Fhalf,L',iso,wh,lift,half,plus,hn,hu,mark,sm,sympos,seam⟩:=
    the_same_actual_finite_limit_rooms_construct_the_original_double_and_keep_its_ADM_Spin_frame_from_the_page_signs_alone
      Y U₀ Uo₀ L T.a T.ap small sep orig room radius base cycles
      B.positivePoints B.π C o P g F₀ p₀ L₀ B.K (fun _=>ax)
      cf cb cSC cGram oUnit frame sy po pf pb gp (fun _ z=>rfl)
      (fun j=>(grab j).2.2.2.2.2.2.2.2.2.1) (fun j=>(grab j).2.2.2.2.2.2.1)
      (fun j=>(grab j).2.2.2.2.2.2.2.2.2.2.2.1) (fun j=>(grab j).2.2.2.2.2.2.2.2.2.2.2.2.1)
      B.seam keeps flip parity B.overlap
  let hp (p:U):= (plus p).1
  let hm (p:U):= (plus p).2.1
  have sameHand(p:U):hand p.val=G.sigma (B.π p):=by
    let q:=B.π p
    let z:=C.chart q q
    have hz:z∈(C.chart q).target:=(C.chart q).map_source (C.memSource q)
    have us:hand p.val*hand p.val=1:=by rcases hu p.val with h|h <;> rw [h] <;> norm_num
    have f:=mark p.val z
    rw [hm p,(plus p).2.2,half q z hz,frame q z hz] at f
    rw [←center q]
    exact one_identical_physical_spin_coframe_cannot_choose_another_hand_on_the_same_positive_Gram
      (hand p.val) (o.sign q (C.chart q q)) us (oUnit q z hz) (C.metric q z) (sy q z hz) (po q z hz) f.symm
  have rs(p q:X)(x:X)(xp:x∈(A.chart p).source)(xq:x∈(A.chart q).source):
      ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x):=by
    apply (sm p q).contDiffAt (((A.spinOverlap p q).isOpen).mem_nhds ?_)
    exact ⟨(A.chart p).map_source xp,by change (A.chart p).symm (A.chart p x)∈(A.chart q).source;rwa [(A.chart p).left_inv xp]⟩
  have transSym(p y)(hy:y∈(A.chart p).target):(A.metric p y).transpose=A.metric p y:=
    Matrix.ext (fun i j=>(sympos p y hy).1 j i)
  have trueRef(p:{x:X|r x=0})(x:X)(hx:x∈(A.chart p.val).source):
      A.chart p.val (ρ x)=actualGraphFaceReflect (A.chart p.val x):=by
    have nop:p.val∉U:=by change ¬0<r p.val;rw [p.property];exact lt_irrefl 0
    have nor:ρ p.val∉U:=by change ¬0< -(r p.val);rw [p.property,neg_zero];exact lt_irrefl 0
    obtain ⟨j,_,eq,_⟩:=seam p.val nop nor
    rw [eq] at hx ⊢
    exact flip j x hx
  letI : ChartedSpace V X := A.actualSamePhysicalChartedSpace
  obtain ⟨part,man,af,ab,test,null,_,_,_,ori,_,_,_,_,_,_,scal,GG,KG,val⟩:=
    the_same_actual_finite_double_and_its_one_original_Gauss_book_supply_all_measured_halves_scalar_rows_and_smooth_test_inputs
      bc bn compact B.π A C hp hm iso rs transSym (fun p y h=>(sympos p y h).2) trueRef G G₁
  have both:∀j,ContMDiffOn CutModel CutModel ∞ (B.K j).chart (B.K j).chart.source ∧
      ContMDiffOn CutModel CutModel ∞ (B.K j).chart.symm (B.K j).chart.target:=
    every_actual_finite_crossing_room_and_its_own_inverse_are_smooth_in_the_same_measured_physical_double_even_when_the_atlas_uses_another_room
      U Uo B.π C A ρ inv B.K hp (fun p=>(hn p).1)
      (fun x h hr=>let s:=seam x h hr; s.imp (fun j e=>⟨e.1,e.2.1⟩))
      keeps parity B.overlap
      (fun j=>the_one_actual_physical_section_makes_its_signed_finite_crossing_compatible_in_both_directions_with_every_literal_original_positive_Gauss_room
        U Uo B.π C P g cf cb cGram (B.K j) (pf j) (pb j) (gp j)) man
  exact ⟨A,F,hand,Fhalf,L',hp,hm,iso,wh,lift,half,(fun p=>(plus p).2.2),hn,sameHand,hu,mark,sm,sympos,seam,
    part,man,af,ab,test,null,ori,both,scal,GG,KG,(fun p=>⟨(val p).1,(val p).2.2.2.2.2.2⟩)⟩

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_same_actual_attached_finite_crossings_own_their_measured_Gauss_Spin_double_and_all_its_native_chart_directions

