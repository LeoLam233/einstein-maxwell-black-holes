import C30RSeatSpin.OriginalPhysicalTheSameSolvedOldGraphAndItsPhysicalNarrowHarmonicRoomProduceTheExactFinalOrientedGaussBook
import C30RSeatSpin.OriginalPhysicalTheSameSelectedInnerPacketsAndActualSolvedClockBothFeedTheOriginalGaussSpinBookWithoutIdentifyingTheirReceipts
import C30RSeatSpin.OriginalPhysicalTheMatchedHarmonicEndRetainsItsWholeRoundRadiusOnEitherActualGaussWritingHandR2
import C30RSeatSpin.OriginalPhysicalTheSpinRestrictionRetainsItsOriginalHodgeAndEveryConstitutiveSourceForTheSameClassificationR2
import C30RSeatSpin.OriginalPhysicalTheSameUncutZeroGraphPaysItsCanonicalGaussLapseAndAllItsOriginalCountedTailsR2
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_ERNST_AND_SECOND_RADIAL_POTENTIAL_DESCEND_TO_THE_PHYSICAL_ORBIT_ON_EVERY_SECTION_AND_THEIR_OWN_HARMONIC_OUTER_TAIL_AUTOMATICALLY_ESCAPES_M73
import TOD2_FORWARD_KN_ACTUAL_THE_SAME_SPACELIKE_SECTION_AND_ITS_EXACT_INTRINSIC_GRAM_PAY_THE_FULL_WRITTEN_METRIC_POSITIVITY_SYMMETRY_AND_ALL_TRUE_SCALAR_JET_COORDINATE_REGISTRATION_RAW_M115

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

theorem the_same_solved_unit_atlas_and_uncut_graph_keep_the_positive_Gauss_Spin_book_with_its_literal_section_and_original_unit_hand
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
      ∃P:RestActualNativeSection B H.outside,P.lift=κ ∧ ∀p y,B.metric p y=P.nativeForm met p y := by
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
    sf,si,tr,sc,full,mark,frame,values',?_,?_,orient,nativeSource,transitions,ss,hs,unitn,orth,pos,(fun q=>(contact q).2.1),?_,markHand,unitHand,fs.1,sectionReader,rfl,cGram⟩
  · simpa only [admEq] using mk
  · simpa only [slot] using dc
  · simpa only [slot] using wc
  · intro q
    rw [kh,jK]
    exact reg q

#print axioms the_same_solved_unit_atlas_and_uncut_graph_keep_the_positive_Gauss_Spin_book_with_its_literal_section_and_original_unit_hand
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
