import C30RSeatSpin.OriginalPhysicalTheLiteralSeamlessMeasuredPagesUseOneOriginalCountedEndExhaustionR2
import C30RSeatSpin.OriginalPhysicalTheSameSeamlessPositiveADMEndSuppliesBothExactDoubledDiracRadiusRows
import C30RSeatSpin.OriginalPhysicalTheSameADMHeightAndTwoFieldsSupplyOneGlobalAmplitudeAndEveryGrowingDiracInfinityInputR2
import C30RSeatSpin.OriginalPhysicalTheSameMeasuredEndExhaustionPaysTheEntireOriginalGaussScalarBound
import integration_tod3.SpinActualTheSamePositiveHalfCarriesItsZeroGaussCostAndScalarPriceBackToTheLiteralOriginalQuotient

/-! In the branch without a finite reflecting face, construct the two
physical pages, true measured exhaustion and growing ADM amplitude on
one fixed original Gauss book. Use only one actual inner lapse sequence
to obtain zero defect and the improved spins, then return them to the
unchanged original charts. No signed auxiliary Maxwell field is added
on the other page. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Topology MeasureTheory Matrix Tod4 SpinClifford RestHarmonic PairedGeometry SpinRegularization Recovery SwitchedFlux
open SpinObstruction EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold ENNReal
noncomputable section
set_option autoImplicit false

variable {M S Q I : Type*} {Y : I→Type*}
  [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [TopologicalSpace Q] [T2Space Q] [Nonempty Q] [SecondCountableTopology Q]
  [MeasurableSpace Q] [BorelSpace Q] [PreconnectedSpace Q] [Fintype I]
  [∀i,TopologicalSpace (Y i)] [∀i,CompactSpace (Y i)]

set_option maxHeartbeats 23000000 in
set_option maxRecDepth 7000 in
theorem the_same_actual_all_extreme_log_roster_and_original_ADM_end_produce_zero_physical_Gauss_defect_and_improved_spinors_on_the_original_quotient
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (O : RestActualOriginalPhysicalEndReceipt H τ)
    (mp : 0<O.sameADMMass)
    (P : ActualSpatialMetricAtlas Q) (F : ActualC30RMarkedSpinLift P)
    (cr : ∀p q x,x∈(P.chart p).source→x∈(P.chart q).source→
      ContDiffAt ℝ ∞ (fun y=>P.chart q ((P.chart p).symm y)) (P.chart p x))
    (sym : ∀p y,y∈(P.chart p).target→(P.metric p y).transpose=P.metric p y)
    (pos : ∀p y,y∈(P.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (P.metric p y) v)
    (hand : Q→ℝ) (hu : ∀q,hand q=1 ∨ hand q= -1)
    (mark : ∀p y,y∈(P.chart p).target→F.coframe p y=actualPhysicalOrientedSpinCoframe (hand p) (P.metric p y))
    {t R : Q→ℝ} {E Z : RestActualSpatialDivergenceField P}
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z) (G₁ : ActualHorizontalPairedFirstGeometry G)
    (wc : Continuous (fun q=>commonDefectWeight (G.S q))) (dc : Continuous (fun q=>defectQuadratic (G.S q)))
    (np : ∀q,0<(G.S q).n) (pFar : ∃q,0<(G.S q).p)
    (n : ℕ→Q) (lapse : Tendsto (fun k=>(G.S (n k)).n) atTop (𝓝 0))
    (C : ∀i,ActualTopologicalProductCollar Q (Y i)) (z : I→ℝ)
    (deep : ∀i,(C i).lower<z i) (zp : ∀i,0≤z i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U:Set Q) ((C j).U:Set Q)))
    (core : IsCompact (originalDistinctAngularEndCut C z (Finset.univ : Finset I)))
    (j : I) (q : Q) (rOld : ℝ)
    (radius : ∀x∈(C j).U,x∈(P.chart q).source ∧ actualSpinRawOriginalCollarClock (C j) x=Real.log ‖P.chart q x‖)
    (outer : ∀y : SpaceModel,rOld≤‖y‖→y∈(P.chart q).target ∧ (P.chart q).symm y∈(C j).U)
    (W : SpaceModel≃L[ℝ]SpaceModel) (normW : ∀y,‖W y‖=‖y‖)
    (R₁ k C₀ K : ℝ) (kp : 0<k) (Cp : 0≤C₀) (Kp : 0≤K) :
    letI : ChartedSpace SpaceModel Q := P.actualSamePhysicalChartedSpace
    let L := trueOuterErnstLapse H τ O ∘ W
    let g := P.metric q
    let f := Filter.comap (fun y : SpaceModel=>‖y‖) atTop
    (∀i,ContMDiffOn CutModel RModel ∞ (actualSpinRawOriginalCollarClock (C i)) (C i).U) →
    (∀i,∃T V Grad Emax Zmax Rmax : ℝ,0≤V ∧
      (∀r≥T,P.volume {x|x∈(C i).U ∧ actualSpinRawOriginalCollarClock (C i) x∈Icc r (r+1)}≤ENNReal.ofReal V) ∧
      ∀x∈(C i).U,T≤actualSpinRawOriginalCollarClock (C i) x→
        let w := F.nativeScalarGradient x (actualSpinRawOriginalCollarClock (C i) ∘ (P.chart x).symm) (P.chart x x)
        SpinClifford.dot w w≤Grad ∧ |E.pairing (actualSpinRawOriginalCollarClock (C i)) x|≤Emax ∧
          |Z.pairing (actualSpinRawOriginalCollarClock (C i)) x|≤Zmax ∧
          |actualNativeFullScalarCurvature (P.metric x) (P.chart x x)|≤Rmax) →
    Tendsto (fun y a b=>nativeSpinConformalMetric g L y a b) f (𝓝 actualSpinIdentitySlots) →
    (∀ᶠy in f,(L y)^2*actualNativeMetricAxisJetCost (nativeSpinConformalMetric g L) y
      ≤C₀*Real.exp (-k*Real.log ‖y‖)) →
    (∀y : SpaceModel,R₁≤‖y‖→y∈(P.chart q).target ∧
      |actualNativeElectricCoefficient g (actualPhysicalTransportNativeEPlus E Z q) y y/2-1|
        ≤K*((1+Real.log ‖y‖)/‖y‖)) →
    Tendsto (fun y=>L y • actualPhysicalTransportNativeEPlus E Z q y-actualNativeFrameD g L y) f (𝓝 0) →
    (∀x,defectQuadratic (G.S x)=0) ∧ (∀x,G₁.K x=0 ∧ E.divergence x=0) ∧
    (∃B≥0,∀x,|R x|≤B) ∧
    ∀x,Nonempty (ActualLocalImprovedLimitAtPoint P (fun a=>Real.log ((G.S a).p+(G.S a).n)) x) := by
  classical
  letI : ChartedSpace SpaceModel Q := P.actualSamePhysicalChartedSpace
  intro L g f raw prices near jet radial vector
  let b : Q→ℝ := actualSeamlessOriginalBoundaryHeight
  let X := ActualSpinCompactHeightDouble b
  let U := actualSpinGenuineOriginalOpenHalfOfConstructedDouble b
  let Uo : IsOpen U := actual_spin_the_true_signed_height_makes_the_genuine_positive_sheet_open b
  let e : U≃ₜ Q := actualSeamlessOriginalPositiveProjection
  let ρ := actualSpinTrueCompactHeightDoubleReflection b
  let s := actualSpinSignedCompactHeightDouble b
  letI : IsManifold CutModel ∞ Q := P.actual_same_physical_charts_make_the_genuine_smooth_manifold cr
  letI : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace (H:=SpaceModel) Q
  letI : SigmaCompactSpace Q := inferInstance
  have bc : Continuous b := continuous_const
  have closedX := (actual_spin_the_genuine_compact_face_double_is_closed_and_its_two_exact_projections_are_continuous b bc).1
  letI : T2Space X := inferInstanceAs (T2Space ({x : Q×ℝ | |x.2|=b x.1} : Set (Q×ℝ)))
  letI : SecondCountableTopology X := inferInstanceAs (SecondCountableTopology ({x : Q×ℝ | |x.2|=b x.1} : Set (Q×ℝ)))
  letI : LocallyCompactSpace X := closedX.locallyCompactSpace
  letI : SigmaCompactSpace X := closedX.sigmaCompactSpace
  letI : NormalSpace X := inferInstance
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  letI : Nonempty U := ⟨e.symm q⟩
  letI : Nonempty X := ⟨(e.symm q).val⟩
  obtain ⟨noFace,A,F',m,chart,gram,iso,negative,smooth,shape,coframe,_lift,_neg,sign,marked,⟨partition⟩,_measure,
    ⟨G',J',measured⟩,man⟩ :=
    the_same_all_extreme_original_open_section_constructs_one_seamless_measured_spin_double_with_no_second_field_or_doubled_metric
      P F cr sym pos hand hu mark G G₁
  letI : ChartedSpace SpaceModel X := A.actualSamePhysicalChartedSpace
  letI : IsManifold CutModel ∞ X := man.1
  obtain ⟨D,readTail,readDepth,sameHeight,carry,V,Vp,vol,curv,grad,bounds⟩ :=
    the_same_seamless_measured_physical_atlas_receives_one_dirac_exhaustion_from_its_literal_original_roster
      A P F' F E Z C z deep zp sep core chart gram (fun p=>(negative p).1) (fun p=>(coframe p).1)
      man.1 inferInstance raw prices
  let p : U := e.symm q
  have eq : e p=q := e.apply_symm_apply q
  have native (x : Q) (hx : x∈(C j).U) :
      x∈(P.chart (e p)).source ∧ actualSpinRawOriginalCollarClock (C j) x=Real.log ‖P.chart (e p) x‖ := by
    rw [eq]
    exact radius x hx
  have back (y : SpaceModel) (hy : rOld≤‖y‖) :
      y∈(P.chart (e p)).target ∧ (P.chart (e p)).symm y∈(C j).U := by
    rw [eq]
    exact outer y hy
  obtain ⟨inU,inChart,rad,write⟩ :=
    the_same_actual_seamless_Dirac_height_keeps_both_literal_ADM_radius_rows_in_the_original_positive_harmonic_chart
      A P D j (C j) (z j) rOld (zp j) p chart (readTail (false,j)) (readDepth (false,j)) native back
  let Rc := max R₁ (max rOld (Real.exp (z j+3)))
  have out (y : SpaceModel) (hy : Rc≤‖y‖) :
      y∈(A.chart p.val).target ∧ (A.chart p.val).symm y∈D.tail (false,j) ∧
        D.depth (false,j) ((A.chart p.val).symm y)=Real.log ‖y‖ :=
    write y ((le_max_right _ _).trans hy)
  have aSym (r : X) (y : SpaceModel) (hy : y∈(A.chart r).target) :
      ∀i j,A.metric r y i j=A.metric r y j i :=
    fun i j=>congrFun (congrFun (shape r y hy).1 j) i
  have aPos (r : X) (y : SpaceModel) (hy : y∈(A.chart r).target) := (shape r y hy).2
  have fw : ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p.val) (A.chart p.val).source :=
    contMDiffOn_chart (I:=CutModel) (n:=∞) (x:=p.val)
  have bw : ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p.val).symm (A.chart p.val).target := man.2.1 p.val
  have gprice (y : SpaceModel) (hy : Rc≤‖y‖) :
      y∈(P.chart (e p)).target ∧
      |actualNativeElectricCoefficient (P.metric (e p)) (actualPhysicalTransportNativeEPlus E Z (e p)) y y/2-1|
        ≤K*((1+Real.log ‖y‖)/‖y‖) := by
    rw [eq]
    exact radial y ((le_max_left _ _).trans hy)
  obtain ⟨Λ,Hr,Br,_reg,lp,ls,_germ,_large,cal,metric,opt,price,nonneg,shell,priceLimit⟩ :=
    the_one_original_physical_ADM_book_produces_its_actual_global_positive_amplitude_and_all_matched_growing_Dirac_rim_inputs
      H τ O mp A P F' U Uo e chart gram smooth E Z p D (false,j) inChart inU fw bw (m p.val)
      (sign p.val) (aSym p.val) (aPos p.val) (marked p.val) (man.2.2 _ D.height_smooth)
      (grad (false,j)) W normW rad Rc k C₀ K out (bounds (false,j))
      (by simpa only [eq] using near) (by simpa only [eq] using jet) gprice (by simpa only [eq] using vector)
  let t₀ := actualSpinThresholdFromItsOneOriginalGaussBook e t
  have iv (x : X) : ρ (ρ x)=x :=
    (actual_spin_the_real_reflection_swaps_open_sides_and_identifies_exactly_the_original_marked_zero_height
      b (fun _=>zero_le_one) x).1
  have sc : Continuous s := (actual_spin_the_genuine_compact_face_double_is_closed_and_its_two_exact_projections_are_continuous b bc).2.1
  have side : U={x|0<s x} := rfl
  have flip (x : X) : s (ρ x)= -s x := rfl
  have con : IsPreconnected U := by
    have rangeRead : Set.range (fun q : Q=>(e.symm q).val)=U := by
      ext x
      constructor
      · rintro ⟨a,rfl⟩
        exact (e.symm a).property
      · intro hx
        exact ⟨e ⟨x,hx⟩,congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)⟩
    rw [←rangeRead]
    exact isPreconnected_range (continuous_subtype_val.comp e.symm.continuous)
  have compW : Continuous (fun x=>commonDefectWeight (G'.S x)) := by
    convert wc.comp e.continuous using 1
    funext x
    exact congrArg commonDefectWeight (measured x).1
  have compD : Continuous (fun x=>defectQuadratic (G'.S x)) := by
    convert dc.comp e.continuous using 1
    funext x
    exact congrArg defectQuadratic (measured x).1
  have pSeed : ∃x : U,0<(G'.S x).p := by
    obtain ⟨x,px⟩ := pFar
    exact ⟨e.symm x,by rwa [(measured (e.symm x)).1,e.apply_symm_apply]⟩
  have nPositive (x : U) : 0<(G'.S x).n := by rw [(measured x).1];exact np (e x)
  let n' : ℕ→U := e.symm ∘ n
  have lim : Tendsto (fun k=>(G'.S (n' k)).n) atTop (𝓝 0) := by
    apply lapse.congr
    intro k
    change (G.S (n k)).n=(G'.S (e.symm (n k))).n
    rw [(measured (e.symm (n k))).1,e.apply_symm_apply]
  obtain ⟨_sequence,_tau,zero,shapeZero,improved⟩ :=
    D.actual_one_original_ADM_and_the_same_all_degenerate_physical_end_slots_give_zero_defect_without_a_finite_face_book
      F' partition man.2.1 smooth (fun x y hy=>(shape x y hy).1) aPos U Uo ρ iso iv sameHeight
      m sign marked t₀ s G' J' man.2.2 sc side flip noFace con V Vp vol curv grad carry bounds
      p.val (false,j) inChart inU Λ ls (fun y _=>lp ((A.chart p.val).symm y)) O.sameADMMass mp Rc k C₀ K kp Cp Kp
      rad out cal metric opt price Hr Br nonneg compW compD nPositive n' lim pSeed shell priceLimit
  obtain ⟨B,Bp,scalar⟩ :=
    the_same_actual_spatial_atlas_and_its_measured_end_exhaustion_pay_one_global_original_scalar_bound_on_the_positive_half
      D A U smooth (fun x y hy=>(shape x y hy).1) aPos curv
  obtain ⟨cost,_,bound⟩ :=
    actual_the_same_positive_half_and_original_quotient_Gauss_rows_carry_the_zero_cost_and_the_scalar_bound_back_without_a_second_estimate
      e G' G (fun x=>(measured x).1) (fun x=>(measured x).2.2.1) zero B Bp scalar
  have zeroShape (x : Q) : G₁.K x=0 ∧ E.divergence x=0 := by
    let u := e.symm x
    have k0 := (shapeZero u).1
    rw [(measured u).2.2.2.2.2.2,show e u=x from e.apply_symm_apply x] at k0
    have z0 : E.divergence (e u)=0 := (shapeZero u).2
    rw [show e u=x from e.apply_symm_apply x] at z0
    exact ⟨k0,z0⟩
  refine ⟨cost,zeroShape,bound,fun x=>?_⟩
  let u := e.symm x
  obtain ⟨d⟩ := improved u
  let AP := A.restrictOpen U Uo
  obtain ⟨fw',inv',th,sh⟩ :=
    actual_spin_the_restricted_positive_chart_and_its_inverse_are_exactly_the_original_written_chart e P chart
  let c := d.index
  have xs : e u∈(P.chart (e c)).source := by
    have in' : u∈(AP.chart c).source := d.contains
    rwa [sh c] at in'
  have cc : P.chart (e c) (e u)=AP.chart c u := (fw' c u).symm
  have xeq : e u=x := e.apply_symm_apply x
  have gg : P.metric (e c)=AP.metric c := (gram c).symm
  have lread : (fun a=>Real.log ((G.S a).p+(G.S a).n)) ∘ (P.chart (e c)).symm =
      (fun a=>Real.log ((G'.S a).p+(G'.S a).n)) ∘ (AP.chart c).symm := by
    funext y
    change Real.log ((G.S ((P.chart (e c)).symm y)).p+(G.S ((P.chart (e c)).symm y)).n)=
      Real.log ((G'.S ((AP.chart c).symm y)).p+(G'.S ((AP.chart c).symm y)).n)
    rw [(measured ((AP.chart c).symm y)).1,inv' c y]
  refine ⟨{
    index := e c
    contains := xeq ▸ xs
    domain := d.domain
    open_domain := d.open_domain
    in_target := ?_
    center := ?_
    spin := d.spin
    smooth := d.smooth
    center_positive := ?_
    improved := ?_ }⟩
  · rw [←th c]
    exact d.in_target
  · rw [←xeq,cc]
    exact d.center
  · rw [←xeq,cc]
    exact d.center_positive
  · intro y hy i
    rw [gg,lread]
    exact d.improved y hy i

#print axioms the_same_actual_all_extreme_log_roster_and_original_ADM_end_produce_zero_physical_Gauss_defect_and_improved_spinors_on_the_original_quotient
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
