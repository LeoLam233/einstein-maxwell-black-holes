import C30RSeatSpin.OriginalPhysicalTheSameUncutGaussSpinBookAlsoKeepsTheActualOriginalCountedTerminalSpacetimeFields

/-! Preserve the literal Gauss electric field and the stationary shift
curvature before closing the existential about the Spin atlas. Both end
types use the same final section, normal, rotation, and chart derivatives. -/
/-! The already solved old section and the actual uncut final section
produce one physical Gauss and Spin book. The latter uses the original
literal harmonic restriction or its actual Hodge writing, with unchanged
Cartesian readers, metric representatives, fields and spacetime events.
The original raw material cut supplies the packet geometry rather than
another maximal graph or a previously evaluated old energy. -/

namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology MeasureTheory Tod4 Recovery RestHarmonic SpinClifford PairedGeometry C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance
open SpinEnd EMClassification.PairedFlux EMClassification.Tod3.C30RSeatFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem the_same_solved_unit_atlas_and_uncut_graph_keep_their_native_electric_and_shift_curvature_on_the_actual_positive_spin_book
    (adm D : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H)
    (unit:D.a=1) (ae:D.electric=Qe.a) (be:D.magnetic=Qe.b) (te:D.twist=Qe.ψ)
    (R : OriginalC30RSignedDegreeSection H)
    (old book : ActualGraphNativeLogClockCollars (C30RBase H) (Option (edgeComponents R.sectionSet)))
    (packet : ∀i:edgeComponents R.sectionSet,
      C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (registered : ∀i:edgeComponents R.sectionSet,
      (book.room (some i):Set (C30RBase H))=(packet i).chart.source ∧
      book.depth (some i)=fun q=>((packet i).chart q).1)
    (outer : OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere)) (a₀ : ℝ)
    (outerTarget : outer.target=Ioi a₀×ˢ(univ:Set ActualEndUnitSphere))
    (outerRoom : (book.room none:Set (C30RBase H))=outer.source)
    (outerDepth : book.depth none=fun q=>(outer q).1)
    {uₒ u:C30RBase H→ℝ} {k:OpenPartialHomeomorph (C30RBase H) SpaceModel}
    (Ka:RestMassActualOneGraphNativeADMBook H τ D uₒ k) (tag:Ka.hasNativeWindows)
    (mp:0<D.sameADMMass) (subunit:∀q,0<Ka.N q ∧ Ka.N q<1)
    (gap:∀x∈H.outside,c30rOriginalF H x<1)
    (eOld:OpenPartialHomeomorph (C30RBase H) SpaceModel) (q₀:C30RBase H)
    (qk:q₀∈eOld.source) (r:ℝ) (rp:0<r)
    (kt:eOld.target={y:SpaceModel|r<‖y‖})
    (eOldRoom:eOld.source=(book.room none:Set (C30RBase H)))
    (literal:(eOld:C30RBase H→SpaceModel)=(k:C30RBase H→SpaceModel))
    (rad:∀q∈outer.source,(outer q).1=Real.log ‖k q‖):
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    letI : MeasurableSpace (C30RBase H) := borel _
    letI : BorelSpace (C30RBase H) := ⟨rfl⟩
    letI : Nonempty (C30RBase H) := ⟨q₀⟩
    letI := H.actualOutsideOrbitSecondCountable
    let σₒ : C30RBase H→H.actualOutsideOpen := fun q=>D.product (uₒ q,q)
    let σ : C30RBase H→H.actualOutsideOpen := fun q=>D.product (u q,q)
    let κ : C30RBase H→M := fun q=>(σ q).val
    let met := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let ν := c30rTod5SamePhysicalCanonicalFinalNormal D Qe u
    let V := knActualDiracSecondPotentialOnTheGenuineSection H D σ
    let po := fun q=> -(V q).re
    let N := fun q=> -met (κ q) (ν q) (D.a⁻¹ • H.T (κ q))
    let ra := max D.cutRadius 0+1
    let far := D.A.toPhysicalChart
    let qE := restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation ra
    let qM := restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation ra
    let c := ((qE:ℂ)-Complex.I*(qM:ℂ))/(D.sameADMMass:ℂ)
    ContMDiffOn CutModel NativeSpaceModel ∞ eOld eOld.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ eOld.symm eOld.target →
    ContMDiff CutModel RModel ∞ uₒ →
    (∀q,c30rTod5CofinalNativeMaximalAt D Qe 1 q (c30rNativeHeight H uₒ q)) →
    ContMDiff CutModel RModel ∞ u →
    (∀q,c30rZeroPhysicalGraphLaw D Qe q (c30rNativeHeight H u q)) →
    ∃ θ : ℝ,Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase c ∧
      qE=D.sameADMMass*Real.sqrt (Complex.normSq c)*Real.cos θ ∧
      qM=D.sameADMMass*Real.sqrt (Complex.normSq c)*Real.sin θ ∧
      ∃ (A B : ActualSpatialMetricAtlas (C30RBase H)) (o : RestActualSpatialClosedOrientedTwo B)
        (E Z : RestActualSpatialDivergenceField B)
        (G : ActualUnreflectedPhysicalPairedGeometry (fun q=>(4/5:ℝ)*(N q/(po q+2)))
          (fun q=>actualNativeFullScalarCurvature (A.metric q) (A.chart q q)) E Z)
        (G₁ : ActualHorizontalPairedFirstGeometry G) (F : ActualC30RMarkedSpinLift B),
      B.metric=A.metric ∧ B.volume=A.volume ∧
      (B.chart q₀=eOld ∨ B.chart q₀=knActualReflectedPhysicalOrbitChart eOld) ∧
      (B.chart q₀).target={y : SpaceModel | r<‖y‖} ∧ outer.source⊆(B.chart q₀).source ∧
      (∀q∈outer.source,(outer q).1=Real.log ‖B.chart q₀ q‖) ∧
      (∀p y,B.metric p y=knActualOriginalSectionIntrinsicMetric B κ met p y) ∧
      (∀p,actualNativeFullScalarCurvature (A.metric p) (A.chart p p)=
        actualNativeFullScalarCurvature (B.metric p) (B.chart p p)) ∧
      (∀p,ContMDiffOn CutModel CutModel ∞ (B.chart p) (B.chart p).source) ∧
      (∀p,ContMDiffOn CutModel CutModel ∞ (B.chart p).symm (B.chart p).target) ∧
      (∀p q,ContDiffOn ℝ ∞ (B.transition p q) (B.spinOverlap p q)) ∧
      (∀p,SimplyConnectedSpace (B.chart p).source) ∧
      (∀p y,y∈(B.chart p).target→(∀i j,B.metric p y i j=B.metric p y j i) ∧
        ∀v : Tangent,v≠0→0<spinPhysicalQuadratic (B.metric p y) v) ∧
      (∀p y,y∈(B.chart p).target→F.coframe p y=actualPhysicalOrientedSpinCoframe (G.sigma p) (B.metric p y)) ∧
      Nonempty (ActualGenuineWholeTailSpinFrame F (B.chart q₀)) ∧
      (∀q,(G.S q).p=knActualPhysicalOriginalRadialPotential H D q ∧ (G.S q).n=N q ∧ G.sigma q=1) ∧
      Continuous (fun q=>defectQuadratic (G.S q)) ∧ Continuous (fun q=>commonDefectWeight (G.S q)) ∧
      KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ B ∧
      (∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ B θ q
        (G.S q) (G₁.K q) (G.fE q) (G.X q) (G.db q) (G.b q)) ∧
      (∀p q x,x∈(B.chart p).source∩(B.chart q).source→
        ContDiffAt ℝ ∞ (B.transition p q) (B.chart p x)) ∧
      ContMDiff CutModel STModel ∞ σ ∧ (∀q,H.actualOrbitProjection (σ q)=q) ∧
      (∀q,met (κ q) (ν q) (ν q)= -1) ∧
      (∀q v,met (κ q) (ν q) (mfderiv CutModel STModel κ q v)=0) ∧
      (∀q v,v≠0→0<met (κ q) (mfderiv CutModel STModel κ q v) (mfderiv CutModel STModel κ q v)) ∧
      (∀q,0<N q) ∧
      (∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ B θ q
        (G.S q) (G₁.K q) (G.fE q) (G.X q) (G.db q) (G.b q)) ∧
      (∀p,o.sign p (B.chart p p)=G.sigma p) ∧
      (∀p y,y∈(B.chart p).target → o.sign p y*o.sign p y=1) ∧
      (∀φ:C30RBase H→ℝ,ContMDiff CutModel RModel ∞ φ → restActualSpatialWrittenSmooth B φ) ∧
      ∃P:RestActualNativeSection B H.outside,P.lift=κ ∧
      (∀p y,B.metric p y=P.nativeForm met p y) ∧
      (∀p y,o.sign p y=restMassActualNativeSectionPointSign H D.orientation (P.lift∘(B.chart p).symm) y) ∧
      let Rθ:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ
      let electric:MetricField M:=fun z=>(Rθ z).2
      let rotation:MetricField M:=fun z=>(Rθ z).1
      let shift:((z:M)→TVec z→L[ℝ]ℝ):=fun z=>met z (D.a⁻¹ • H.T z)
      (∀p y i,E.vector p y i=restMassActualNativeSectionPointSign H D.orientation (κ∘(B.chart p).symm) y*
        restActualSpatialCyclicDensity (P.nativeForm electric p y) i/actualHorizontalChartDensity (B.metric p) y) ∧
      Z.vector=knActualPhysicalRaisedSectionCurvatureOnShift P rotation shift := by
  classical
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  letI : MeasurableSpace (C30RBase H) := borel _
  letI : BorelSpace (C30RBase H) := ⟨rfl⟩
  letI : Nonempty (C30RBase H) := ⟨q₀⟩
  letI := H.actualOutsideOrbitSecondCountable
  intro σₒ σ κ met ν V po N ra far qE qM c kf ki uoc oldlaw uc law
  obtain ⟨θ,phase,qEa,qMa,A,P₀,E₀,Z₀,G₀,K₀,ori,pl,marks,metric,Er,Zr,values,Ksym,Ktr,Ksq,
    source,rows,sypos,jets,dc,wc,gn,chartSF,J₀,jK,o₀,ort,un,hand⟩ :=
    the_already_solved_old_graph_and_the_same_final_horizontal_graph_pay_the_original_Gauss_book_in_the_actual_narrow_harmonic_room_without_rebuilding_the_old_atlas
      D Qe unit ae be te Ka tag mp subunit gap q₀ eOld qk kf ki uoc oldlaw uc law
  have mk : A.chart q₀=eOld ∨ A.chart q₀=knActualReflectedPhysicalOrbitChart eOld := by
    simpa only [if_pos rfl,if_true] using marks q₀
  have oldOuter : eOld.source=outer.source := eOldRoom.trans outerRoom
  have es : outer.source={q:C30RBase H|q∈eOld.source ∧ r<‖eOld q‖} := by
    ext q
    constructor
    · intro h
      have qold : q∈eOld.source := oldOuter.symm ▸ h
      have z : eOld q∈eOld.target := eOld.map_source qold
      rw [kt] at z
      exact ⟨qold,z⟩
    · intro h
      exact oldOuter ▸ h.1
  have er : ∀q∈outer.source,(outer q).1=Real.log ‖eOld q‖ := by
    intro q h
    rw [congrFun literal q]
    exact rad q h
  obtain ⟨_,round,_,af,dep,_⟩ :=
    the_whole_matched_harmonic_outer_clock_is_the_exact_cartesian_radius_in_both_actual_gauss_hands_including_the_same_cut
      eOld (A.chart q₀) outer r r le_rfl kt es er mk
  have diff : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q) := by
    intro p q
    let X : Set SpaceModel := A.spinOverlap p q
    have sub : X⊆(A.chart p).target := fun _ h=>h.1
    have maps : MapsTo (A.chart p).symm X (A.chart q).source := fun _ h=>h.2
    exact contMDiffOn_iff_contDiffOn.mp (((chartSF q).1).comp (((chartSF p).2).mono sub) maps)
  obtain ⟨B,o,E,Z,G,J,F,admEq,vol,metEq,sf,si,tr,sc,mark,frame,os,of,
    slot,st,fe,sh,db,bc,kh,ev,zv,de,dz,rr,reg⟩ :=
    the_fixed_actual_material_clock_packets_and_the_same_solved_clock_keep_the_original_Gauss_Spin_and_all_four_real_rows_without_equating_distinct_ADM_records
      D adm R old book packet registered outer a₀ outerTarget outerRoom outerDepth A o₀ G₀ J₀
      σ θ K₀ rows hand q₀ r rp.le round af un
      (fun p y hy=>(sypos p y hy).1) (fun p y hy=>(sypos p y hy).2)
      diff (fun p=>(chartSF p).1) (fun p=>(chartSF p).2)
  have bend : (B.chart q₀).target={y:SpaceModel|r<‖y‖} := by rw [admEq]; exact round
  have afB : outer.source⊆(B.chart q₀).source := by rw [admEq]; exact af
  have depB : ∀q∈outer.source,(outer q).1=Real.log ‖B.chart q₀ q‖ := by rw [admEq]; exact dep
  have sameView := the_actual_restriction_to_spin_rooms_keeps_the_original_positive_Hodge_true_constitutive_source_and_full_physical_induced_Gram_for_classification
    D σ A B metEq (fun q=>(rr q).1) (fun q=>(rr q).2)
  have orient : KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ B :=
    sameView.1.mpr ori
  have nativeSource (q : C30RBase H) : KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ B θ q
      (G.S q) (J.K q) (G.fE q) (G.X q) (G.db q) (G.b q) := by
    rw [slot,kh,jK,fe,sh,db,bc]
    exact (sameView.2.1 θ q _ _ _ _ _ _).mpr (source q)
  have sameGram (p : C30RBase H) (x : SpaceModel) :
      B.metric p x=knActualOriginalSectionIntrinsicMetric B κ met p x :=
    sameView.2.2.mpr metric p x
  have transitions (p q x : C30RBase H) (hx : x∈(B.chart p).source∩(B.chart q).source) :
      ContDiffAt ℝ ∞ (B.transition p q) (B.chart p x) := by
    have yU : B.chart p x∈B.spinOverlap p q := by
      refine ⟨(B.chart p).map_source hx.1,?_⟩
      change (B.chart p).symm (B.chart p x)∈(B.chart q).source
      rw [(B.chart p).left_inv hx.1]
      exact hx.2
    exact ((tr p q) _ yU).contDiffAt ((B.spinOverlap p q).isOpen.mem_nhds yU)
  have sameR (p : C30RBase H) :
      actualNativeFullScalarCurvature (A.metric p) (A.chart p p)=
        actualNativeFullScalarCurvature (B.metric p) (B.chart p p) := by
    rw [metEq,(show B.chart p p=A.chart p p from congrFun (rr p).1 p)]
  obtain ⟨ss,hs,unitn,orth,pos,contact⟩ :=
    c30rTod2_the_same_final_Gauss_normal_reads_the_exact_scaled_native_lapse_of_its_original_zero_graph
      D Qe unit ae be te u gap uc law
  have fs :=
    kn_actual_every_single_genuine_spacelike_horizontal_section_with_its_registered_intrinsic_metric_already_pays_native_positive_quadratic_Gram_symmetry_and_smooth_scalar_reading_on_every_whole_physical_chart
      H D σ B ss sf si pos sameGram
  have full := fs.2
  have ks : ContMDiff CutModel STModel ∞ κ :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss
  let sectionReader : RestActualNativeSection B H.outside :=
    { lift := κ
      image := fun q _=>(σ q).property
      written := fun p=>ks.comp_contMDiffOn (si p) }
  have cGram (p:C30RBase H)(y:SpaceModel):B.metric p y=sectionReader.nativeForm met p y :=
    sameGram p y
  have markHand (p:C30RBase H):o.sign p (B.chart p p)=G.sigma p:=by
    rw [os,st,congrFun (rr p).1 p]
    exact hand p
  have unitHand (p:C30RBase H)(y:SpaceModel)(hy:y∈(B.chart p).target):o.sign p y*o.sign p y=1:=by
    have handY := the_original_locally_constant_chart_hand_is_its_literal_centre_mark_throughout_the_same_connected_target o sc p y hy
    have positive : G.sigma p=1 := by rw [st];exact (values p).2.2
    rw [handY,markHand p,positive,mul_one]
  let Rθ:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ
  let electric:MetricField M:=fun z=>(Rθ z).2
  let rotation:MetricField M:=fun z=>(Rθ z).1
  let shift:((z:M)→TVec z→L[ℝ]ℝ):=fun z=>met z (D.a⁻¹ • H.T z)
  have coords (p:C30RBase H):
      (κ∘(B.chart p).symm)=(κ∘(A.chart p).symm):=
    congrArg (fun f:SpaceModel→C30RBase H=>κ∘f) (rr p).2
  have writtenEq (p:C30RBase H):
      (sectionReader.lift∘(B.chart p).symm)=(P₀.lift∘(A.chart p).symm):=by
    rw [pl]
    exact coords p
  have pull (F:MetricField M)(p:C30RBase H):
      sectionReader.nativeForm F p=P₀.nativeForm F p:=
    congrArg (fun f:SpaceModel→M=>restMassActualNativeSpatialSectionPull f F) (writtenEq p)
  have pullOne (p:C30RBase H)(y:SpaceModel):
      knActualNativeSectionOneForm sectionReader shift p y=knActualNativeSectionOneForm P₀ shift p y:=by
    funext i
    change shift ((sectionReader.lift∘(B.chart p).symm) y)
      (mfderiv NativeSpaceModel STModel (sectionReader.lift∘(B.chart p).symm) y (endUnitAxis i)) =
      shift ((P₀.lift∘(A.chart p).symm) y)
      (mfderiv NativeSpaceModel STModel (P₀.lift∘(A.chart p).symm) y (endUnitAxis i))
    rw [writtenEq p]
  have readerHand (p:C30RBase H)(y:SpaceModel):
      o.sign p y=restMassActualNativeSectionPointSign H D.orientation
        (sectionReader.lift∘(B.chart p).symm) y:=by
    rw [os,ort,writtenEq p]
  have electricRead (p:C30RBase H)(y:SpaceModel)(i:Ix3):
      E.vector p y i=restMassActualNativeSectionPointSign H D.orientation (κ∘(B.chart p).symm) y*
        restActualSpatialCyclicDensity (sectionReader.nativeForm electric p y) i/actualHorizontalChartDensity (B.metric p) y:=by
    rw [ev,coords p,pull electric p,metEq]
    exact Er p y i
  have rotationRead:Z.vector=knActualPhysicalRaisedSectionCurvatureOnShift sectionReader rotation shift:=by
    rw [zv,Zr]
    funext p y
    unfold knActualPhysicalRaisedSectionCurvatureOnShift
    rw [pull rotation p,pullOne p y,metEq]
  have pp (q : C30RBase H) : po q=knActualPhysicalOriginalRadialPotential H D q := by
    have h := kn_actual_the_same_real_second_potential_is_read_on_every_representative_of_the_original_orbit_without_any_boundedness_or_smoothness_of_the_section_clock
      H D (σ q)
    rw [hs q] at h
    exact h.symm
  have values' (q : C30RBase H) :
      (G.S q).p=knActualPhysicalOriginalRadialPotential H D q ∧ (G.S q).n=N q ∧ G.sigma q=1 := by
    rw [slot,st]
    exact ⟨(values q).1.trans (pp q),(values q).2⟩
  refine ⟨θ,phase,qEa,qMa,A,B,o,E,Z,G,J,F,metEq,vol,?_,bend,afB,depB,sameGram,sameR,
    sf,si,tr,sc,full,mark,frame,values',?_,?_,orient,nativeSource,transitions,ss,hs,unitn,orth,pos,(fun q=>(contact q).2.1),?_,markHand,unitHand,fs.1,sectionReader,rfl,cGram,readerHand,electricRead,rotationRead⟩
  · simpa only [admEq] using mk
  · simpa only [slot] using dc
  · simpa only [slot] using wc
  · intro q
    rw [kh,jK]
    exact reg q

#print axioms the_same_solved_unit_atlas_and_uncut_graph_keep_their_native_electric_and_shift_curvature_on_the_actual_positive_spin_book
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Matrix ContinuousLinearMap MeasureTheory
open C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.Recovery Tod3.SpinClifford
open Tod3.PairedGeometry Tod3.SpinEnd Tod3.SpinObstruction.C30RSeatSpin
open EMClassification.PairedFlux EMClassification.Tod3.C30RSeatFlux
open scoped ContDiff Topology Manifold NNReal BoundedContinuousFunction BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The positive Gauss and Spin data at exactly the given uncut section.
The original curvature and Maxwell rows remain registered after restricting
the charts to simply connected Spin rooms. -/
def C30RTod2ActualPositiveGaussSpinWithTheSameFullPhysicalElectricAndShiftCurvature
    {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (u:C30RBase H→ℝ)(outer:OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere))
    (eOld:OpenPartialHomeomorph (C30RBase H) SpaceModel)(q₀:C30RBase H)(r:ℝ):Prop:=
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    letI : MeasurableSpace (C30RBase H) := borel _
    letI : BorelSpace (C30RBase H) := ⟨rfl⟩
    letI : Nonempty (C30RBase H) := ⟨q₀⟩
    letI := H.actualOutsideOrbitSecondCountable
    let σ : C30RBase H→H.actualOutsideOpen := fun q=>D.product (u q,q)
    let κ : C30RBase H→M := fun q=>(σ q).val
    let met := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let ν := c30rTod5SamePhysicalCanonicalFinalNormal D Qe u
    let V := knActualDiracSecondPotentialOnTheGenuineSection H D σ
    let po := fun q=> -(V q).re
    let N := fun q=> -met (κ q) (ν q) (D.a⁻¹ • H.T (κ q))
    let ra := max D.cutRadius 0+1
    let far := D.A.toPhysicalChart
    let qE := restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation ra
    let qM := restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation ra
    let c := ((qE:ℂ)-Complex.I*(qM:ℂ))/(D.sameADMMass:ℂ)
    ∃ θ : ℝ,Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase c ∧
      qE=D.sameADMMass*Real.sqrt (Complex.normSq c)*Real.cos θ ∧
      qM=D.sameADMMass*Real.sqrt (Complex.normSq c)*Real.sin θ ∧
      ∃ (A B : ActualSpatialMetricAtlas (C30RBase H)) (o : RestActualSpatialClosedOrientedTwo B)
        (E Z : RestActualSpatialDivergenceField B)
        (G : ActualUnreflectedPhysicalPairedGeometry (fun q=>(4/5:ℝ)*(N q/(po q+2)))
          (fun q=>actualNativeFullScalarCurvature (A.metric q) (A.chart q q)) E Z)
        (G₁ : ActualHorizontalPairedFirstGeometry G) (F : ActualC30RMarkedSpinLift B),
      B.metric=A.metric ∧ B.volume=A.volume ∧
      (B.chart q₀=eOld ∨ B.chart q₀=knActualReflectedPhysicalOrbitChart eOld) ∧
      (B.chart q₀).target={y : SpaceModel | r<‖y‖} ∧ outer.source⊆(B.chart q₀).source ∧
      (∀q∈outer.source,(outer q).1=Real.log ‖B.chart q₀ q‖) ∧
      (∀p y,B.metric p y=knActualOriginalSectionIntrinsicMetric B κ met p y) ∧
      (∀p,actualNativeFullScalarCurvature (A.metric p) (A.chart p p)=
        actualNativeFullScalarCurvature (B.metric p) (B.chart p p)) ∧
      (∀p,ContMDiffOn CutModel CutModel ∞ (B.chart p) (B.chart p).source) ∧
      (∀p,ContMDiffOn CutModel CutModel ∞ (B.chart p).symm (B.chart p).target) ∧
      (∀p q,ContDiffOn ℝ ∞ (B.transition p q) (B.spinOverlap p q)) ∧
      (∀p,SimplyConnectedSpace (B.chart p).source) ∧
      (∀p y,y∈(B.chart p).target→(∀i j,B.metric p y i j=B.metric p y j i) ∧
        ∀v : Tangent,v≠0→0<spinPhysicalQuadratic (B.metric p y) v) ∧
      (∀p y,y∈(B.chart p).target→F.coframe p y=actualPhysicalOrientedSpinCoframe (G.sigma p) (B.metric p y)) ∧
      Nonempty (EMClassification.Tod3.SpinObstruction.ActualGenuineWholeTailSpinFrame F (B.chart q₀)) ∧
      (∀q,(G.S q).p=knActualPhysicalOriginalRadialPotential H D q ∧ (G.S q).n=N q ∧ G.sigma q=1) ∧
      Continuous (fun q=>defectQuadratic (G.S q)) ∧ Continuous (fun q=>commonDefectWeight (G.S q)) ∧
      KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ B ∧
      (∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ B θ q
        (G.S q) (G₁.K q) (G.fE q) (G.X q) (G.db q) (G.b q)) ∧
      (∀p q x,x∈(B.chart p).source∩(B.chart q).source→
        ContDiffAt ℝ ∞ (B.transition p q) (B.chart p x)) ∧
      ContMDiff CutModel STModel ∞ σ ∧ (∀q,H.actualOrbitProjection (σ q)=q) ∧
      (∀q,met (κ q) (ν q) (ν q)= -1) ∧
      (∀q v,met (κ q) (ν q) (mfderiv CutModel STModel κ q v)=0) ∧
      (∀q v,v≠0→0<met (κ q) (mfderiv CutModel STModel κ q v) (mfderiv CutModel STModel κ q v)) ∧
      (∀q,0<N q) ∧
      (∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ B θ q
        (G.S q) (G₁.K q) (G.fE q) (G.X q) (G.db q) (G.b q)) ∧
      (∀p,o.sign p (B.chart p p)=G.sigma p) ∧
      (∀p y,y∈(B.chart p).target → o.sign p y*o.sign p y=1) ∧
      (∀φ:C30RBase H→ℝ,ContMDiff CutModel RModel ∞ φ → restActualSpatialWrittenSmooth B φ) ∧
      ∃P:RestActualNativeSection B H.outside,P.lift=κ ∧
      (∀p y,B.metric p y=P.nativeForm met p y) ∧
      (∀p y,o.sign p y=restMassActualNativeSectionPointSign H D.orientation (P.lift∘(B.chart p).symm) y) ∧
      let Rθ:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ
      let electric:MetricField M:=fun z=>(Rθ z).2
      let rotation:MetricField M:=fun z=>(Rθ z).1
      let shift:((z:M)→TVec z→L[ℝ]ℝ):=fun z=>met z (D.a⁻¹ • H.T z)
      (∀p y i,E.vector p y i=restMassActualNativeSectionPointSign H D.orientation (κ∘(B.chart p).symm) y*
        restActualSpatialCyclicDensity (P.nativeForm electric p y) i/actualHorizontalChartDensity (B.metric p) y) ∧
      Z.vector=knActualPhysicalRaisedSectionCurvatureOnShift P rotation shift

/-- The actual uncut limit, original old maximal graph, raw inner marks,
literal harmonic chart, and positive Gauss--Spin geometry on one quotient.
The original convergent filling receipt is retained on that same height for
the two distinct types of inner-end analytic estimates. -/
def C30RTod2OneSolvedOriginalLimitWithItsOwnGaussSpinAndAllItsExactCountedAndPairedFields
    (H:ClassificationInput (M:=M) (S:=S))(τ:ℝ):Prop:=
    let Q:=C30RBase H
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    ∃ (Qe:ActualNormalizedErnstPotentials H)(adm N:RestActualOriginalPhysicalEndReceipt H τ)
      (R:OriginalC30RSignedDegreeSection H),
      let I:=edgeComponents R.sectionSet
      let Y (i:I):=↥i.val
      ∃ (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:∀i:I,PhysicalReferenceForOneOriginalMark R i)
        (old C:ActualGraphNativeLogClockCollars Q (Option I))(e:∀i:I,OpenPartialHomeomorph Q (ℝ×Y i))
        (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) old (some i))
        (J₀:∀i:I,ℝ→Y i→M)(k:OpenPartialHomeomorph Q SpaceModel)
        (eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(r:ℝ)(base:Q)
        (w₁:Q→ℝ)(Ka:RestMassActualOneGraphNativeADMBook H τ N w₁ k)
        (w:Q→ℝ)(σ:Q→H.actualOutsideOpen)
        (n:ℕ)(mark:Fin n≃I)
        (W:∀i:I,ActualOriginalOldCutoffAndMaterialSphereForItsSameNormalizedClock R i (D i) C Ka.atlas)
        (eOld:OpenPartialHomeomorph Q SpaceModel)(o:Q)(pADM:NNReal),
        N.a=1 ∧ N.electric=Qe.a ∧ N.magnetic=Qe.b ∧ N.twist=Qe.ψ ∧
        0<N.sameADMMass ∧ (∀p,0<Ka.N p ∧ Ka.N p<1) ∧
        (∀x∈H.outside,c30rOriginalF H x<1) ∧
        ContMDiff CutModel RModel ∞ w₁ ∧ w₁ base=0 ∧
        (∀p,c30rTod5CofinalNativeMaximalAt N Qe 1 p (c30rNativeHeight H w₁ p)) ∧ Ka.hasNativeWindows ∧
        ContMDiff CutModel RModel ∞ w ∧ w base=0 ∧ ContMDiff CutModel STModel ∞ σ ∧
        (∀p,σ p=N.product (w p,p) ∧ H.actualOrbitProjection (σ p)=p ∧
          c30rZeroPhysicalGraphLaw N Qe p (c30rNativeHeight H w p)) ∧
        C30RTod2LiteralRawCollarsOnTheirActualClockRoster R D old e ∧
        (∀i:I,OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) (U i).time.t (J₀ i)) ∧
        (∀i,(C.room (some i):Set Q)=(U i).chart.source ∧ C.depth (some i)=fun p=>((U i).chart p).1) ∧
        (∀i,∀ε>0,∃b:ℝ,∀p∈(C.room (some i):Set Q),b≤C.depth (some i) p→
          |c30rTod2ActualFinalCanonicalGaussKillingLapse N Qe w p|<ε) ∧
        C30RTod6TheUncutHeightKeepsItsOwnConvergentSequenceOfActualMarkedSharpFillings H N adm Qe R P D old e U J₀ eAF base w ∧
        Nonempty (Fin n) ∧
        Pairwise (fun i j:Fin n=>Disjoint (W (mark i)).I.source (W (mark j)).I.source) ∧
        (let T:Option (Fin n)→ℕ→Set Q:=fun
          | none,j=>{q|q∈k.source ∧ Real.exp (j:ℝ)<‖k q‖}
          | some i,j=>{q|q∈(W (mark i)).I.source ∧ (j:ℝ)<((W (mark i)).I q).1}
         ∀j,IsCompact (⋃i,T i j)ᶜ) ∧
        N.productRadius≤r ∧ N.cutRadius≤r ∧ 0<r ∧
        C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r ∧
        (∀p∈eAF.source,(eAF p).1=Real.log ‖k p‖ ∧ (eAF p).2.val=‖k p‖⁻¹ • k p) ∧
        eOld.target={y:SpaceModel|r<‖y‖} ∧ eOld.source=(C.room none:Set Q) ∧
        eOld.source={q:Q|q∈k.source ∧ r<‖k q‖} ∧
        (eOld:Q→SpaceModel)=(k:Q→SpaceModel) ∧ (eOld.symm:SpaceModel→Q)=(k.symm:SpaceModel→Q) ∧
        o∈eOld.source ∧ ContMDiffOn CutModel NativeSpaceModel ∞ eOld eOld.source ∧
        ContMDiffOn NativeSpaceModel CutModel ∞ eOld.symm eOld.target ∧
        (∀y∈eOld.target,(N.product (0,eOld.symm y)).val=
          restMassActualOriginalHarmonicTailPoint H N.a N.a0 N.m N.A.inverseChart (restTimeWrittenSlice τ y)) ∧
        pADM<1 ∧ LipschitzWith pADM (normOriginalRestHarmonicSpatialDisplacement N.u) ∧
        normOriginalRestHarmonicSpatialDisplacement N.u 0=0 ∧
        C30RTod2ActualPositiveGaussSpinWithTheSameFullPhysicalElectricAndShiftCurvature N Qe w eAF eOld o r

private theorem the_same_outer_log_target_from_its_literal_lifted_writer
    {Q:Type*}[TopologicalSpace Q]
    (e:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (l:OpenPartialHomeomorph Q (ℝ×ULift ActualEndUnitSphere)) (a:ℝ)
    (tar:l.target=Ioi a×ˢ(univ:Set (ULift ActualEndUnitSphere)))
    (src:l.source=e.source)(writ:∀p,l p=((e p).1,ULift.up (e p).2)):
    e.target=Ioi a×ˢ(univ:Set ActualEndUnitSphere):=by
  ext y
  constructor
  · intro hy
    have pp : e.symm y∈l.source := by rw [src];exact e.map_target hy
    have t := l.map_source pp
    rw [writ,e.right_inv hy,tar] at t
    exact ⟨t.1,mem_univ _⟩
  · intro hy
    let z : ℝ×ULift ActualEndUnitSphere := (y.1,ULift.up y.2)
    have h : z∈l.target := by rw [tar];exact ⟨hy.1,mem_univ _⟩
    let p := l.symm z
    have pE : p∈e.source := src ▸ l.map_target h
    have read : l p=z := l.right_inv h
    have eq : e p=y := by
      have q := (writ p).symm.trans read
      have first := congrArg (fun v:ℝ×ULift ActualEndUnitSphere=>v.1) q
      have second := congrArg (fun v:ℝ×ULift ActualEndUnitSphere=>v.2.down) q
      exact Prod.ext first second
    exact eq ▸ e.map_source pE

theorem c30rTod2_the_same_actual_uncut_root_owns_its_Gauss_Spin_and_keeps_all_its_literal_paired_and_terminal_fields
    (H:ClassificationInput (M:=M) (S:=S))(τ:ℝ)
    (solved:C30RTod6OneOriginalOldAndOneUncutFinalHorizontalSectionOnTheSameCountedExterior H τ):
    C30RTod2OneSolvedOriginalLimitWithItsOwnGaussSpinAndAllItsExactCountedAndPairedFields H τ:=by
  classical
  let Q:=C30RBase H
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Qe,adm,N,R,oe,ae,be,te,lip,origin,unit,na,nm,ne,nb,nt,ni,P,D,old,e,U,J₀,k,eAF,r,base,w₁,σ₁,Ka,w,σ,
    raw,phys,rp,AF,rad,ws₁,w₁₀,σ₁s,oldGraph,tag,oldTails,mass,inh,subunit,gap,ws,w₀,σs,graph,tails,seq⟩:=solved
  let I:=edgeComponents R.sectionSet
  have readOld (q:Q):c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H w₁ q):=(oldGraph q).2.2
  have law (q:Q):c30rZeroPhysicalGraphLaw N Qe q (c30rNativeHeight H w q):=(graph q).2.2.1
  have qa:=ne.trans ae
  have qb:=nb.trans be
  have qψ:=nt.trans te
  have saved:=seq
  obtain ⟨fin,cp,C,B,T,a,L,κ,p₀,j₀,logs,room,depth,src,writ,_⟩:=seq
  letI:Finite I:=fin
  let l:=B.log none
  let a₀:=B.base none
  have ltar:l.target=Ioi a₀×ˢ(univ:Set (ULift ActualEndUnitSphere)):=B.target none
  have lsrc:l.source=eAF.source:=src
  have lread:∀p,l p=((eAF p).1,ULift.up (eAF p).2):=writ
  have targ:=the_same_outer_log_target_from_its_literal_lifted_writer eAF l a₀ ltar lsrc lread
  have room0:(C.room none:Set Q)=l.source:=room none
  have depth0:C.depth none=fun p=>(l p).1:=depth none
  have regs (i:I):(C.room (some i):Set Q)=(U i).chart.source ∧
      C.depth (some i)=fun p=>((U i).chart p).1:=by
    rw [room (some i),depth (some i),(logs i).1]
    exact ⟨rfl,rfl⟩
  have qroom:(C.room none:Set Q)=eAF.source:=room0.trans lsrc
  have qdepth:C.depth none=fun p=>(eAF p).1:=depth0.trans (funext (fun p=>congrArg Prod.fst (lread p)))
  have rad₁(p:Q)(h:p∈eAF.source):(eAF p).1=Real.log ‖k p‖:=(rad p h).1
  obtain ⟨n,mark,W,eOld,o,pADM,non,sep,cof,pr,cr,rpos,round,er,es,lit,back,ho,kf,kb,zero,pP,pLip,pOrig⟩ :=
    c30rTod2_the_same_solved_old_atlas_pays_its_literal_forward_marks_and_harmonic_room_without_reselecting_a_section
      adm N ni lip origin R inh D old C e U raw k eAF r rp AF rad₁ l a₀ ltar room0 depth0 regs lsrc lread Ka
  have trace:∀i,∀ε>0,∃b:ℝ,∀p∈(C.room (some i):Set Q),b≤C.depth (some i) p→
      |c30rTod2ActualFinalCanonicalGaussKillingLapse N Qe w p|<ε:=
    c30rTod2_the_original_counted_logarithmic_tails_control_the_same_final_Gauss_normal_lapse
      N Qe unit qa qb qψ w gap C (fun i=>(U i).chart) (fun i=>(regs i).1) (fun i=>(regs i).2) tails ws law
  have gauss : C30RTod2ActualPositiveGaussSpinWithTheSameFullPhysicalElectricAndShiftCurvature N Qe w eAF eOld o r :=
    the_same_solved_unit_atlas_and_uncut_graph_keep_their_native_electric_and_shift_curvature_on_the_actual_positive_spin_book
      adm N Qe unit qa qb qψ R old C U regs eAF a₀ targ qroom qdepth Ka tag mass subunit gap
      eOld o ho r rpos round er lit rad₁ kf kb ws₁ readOld ws law
  refine ⟨Qe,adm,N,R,P,D,old,C,e,U,J₀,k,eAF,r,base,w₁,Ka,w,σ,n,mark,W,eOld,o,pADM,unit,qa,qb,qψ,
    mass,subunit,gap,ws₁,w₁₀,readOld,tag,ws,w₀,σs,?_,raw,phys,regs,trace,saved,non,sep,cof,pr,cr,rpos,AF,rad,
    round,er,es,lit,back,ho,kf,kb,zero,pP,pLip,pOrig,gauss⟩
  intro p
  exact ⟨(graph p).1,(graph p).2.1,law p⟩

theorem c30rTod2_the_original_closed_AF_exterior_has_its_one_uncut_Gauss_Spin_book_with_both_exact_counted_and_paired_fields
    (H:ClassificationInput (M:=M) (S:=S))(closedAF:H.HasOneOriginalClosedPhysicalAFDecomposition)(τ:ℝ) :
    ∃(z₀:H.FarLabel)(Q₀:ActualNormalizedErnstPotentials H)(D:RestActualOriginalPhysicalEndReceipt H τ),
      D.orientation=Q₀.o ∧ D.electric=Q₀.a ∧ D.magnetic=Q₀.b ∧ D.twist=Q₀.ψ ∧
      let H' := knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
      H'.g=H.g ∧ H'.F=H.F ∧ H'.T=(fun x=>D.a⁻¹ • H.T x) ∧
      H'.selectedEnd.ι=H.selectedEnd.ι ∧ H'.cut.inclusion=H.cut.inclusion ∧ H'.endCount=H.endCount ∧ H'.outside=H.outside ∧
      NormalizesAtEnd H' 1 ∧
      (∀τ' (D':RestActualOriginalPhysicalEndReceipt H' τ'),D'.a=1) ∧
      C30RTod2OneSolvedOriginalLimitWithItsOwnGaussSpinAndAllItsExactCountedAndPairedFields H' τ:=by
  obtain ⟨z₀,Q,D,oe,ea,eb,et,gg,ff,tt,ι,cut,cnt,doc,normal,every,solved⟩:=
    c30rTod6_the_original_compact_cut_and_its_closed_asymptotically_flat_ends_produce_the_same_uncut_horizontal_maximal_section H closedAF τ
  let H':=knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
  exact ⟨z₀,Q,D,oe,ea,eb,et,gg,ff,tt,ι,cut,cnt,doc,normal,every,
    c30rTod2_the_same_actual_uncut_root_owns_its_Gauss_Spin_and_keeps_all_its_literal_paired_and_terminal_fields H' τ solved⟩


end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_same_actual_uncut_root_owns_its_Gauss_Spin_and_keeps_all_its_literal_paired_and_terminal_fields

#print axioms EMClassification.Tod4.c30rTod2_the_original_closed_AF_exterior_has_its_one_uncut_Gauss_Spin_book_with_both_exact_counted_and_paired_fields
