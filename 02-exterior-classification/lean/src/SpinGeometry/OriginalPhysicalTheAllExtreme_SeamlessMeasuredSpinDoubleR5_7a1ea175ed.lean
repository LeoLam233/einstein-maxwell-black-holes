import integration_tod3.SpinActualOneOriginalMetricAndItsGenuineCrossingsConstructTheWholePhysicalDouble
import integration_tod3.SpinActualTheSameOriginalSpinLiftOnTheActualTwoSheetMetricAndItsOwnSphericalBoundaryProductsConstructsTheWholePhysicalDoubleR3
import integration_tod3.SpinActualTheSameOriginalGaussBookIsIntegratedAgainstTheExactPhysicalVolumeOfTheTruePositiveHalf
import Mathlib.Topology.MetricSpace.ProperSpace

/-! When there are no genuine finite faces, one needs no separately
given doubled atlas, Riemannian reflection, or inward seam. The
untruncated physical orbit space has two genuine disjoint copies,
with its original measured Gauss book on the positive side only. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SpinClifford SpatialChartCovariance
open scoped Topology ContDiff Matrix Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

variable {Q : Type*} [TopologicalSpace Q] [Nonempty Q] [SecondCountableTopology Q]
  [MeasurableSpace Q] [BorelSpace Q]

def actualSeamlessOriginalBoundaryHeight : Q→ℝ := fun _=>1

private theorem actualSeamlessOriginalBoundaryHeight_nonnegative (q : Q) :
    0≤actualSeamlessOriginalBoundaryHeight q := zero_le_one

def actualSeamlessOriginalPositiveProjection :
    actualSpinGenuineOriginalOpenHalfOfConstructedDouble (actualSeamlessOriginalBoundaryHeight : Q→ℝ) ≃ₜ Q := by
  have e : actualSpinGenuineOriginalOpenSectionForBoundaryHeight (actualSeamlessOriginalBoundaryHeight : Q→ℝ)=univ :=
    eq_univ_of_forall fun q=>by
      change (0:ℝ)<actualSeamlessOriginalBoundaryHeight q
      exact zero_lt_one
  exact
    (actualSpinTrueOpenHalfIdentifiesExactlyTheOriginalOpenSection actualSeamlessOriginalBoundaryHeight continuous_const
      actualSeamlessOriginalBoundaryHeight_nonnegative).trans ((Homeomorph.setCongr e).trans (Homeomorph.Set.univ Q))

private def seamlessOriginalCollars :
    ActualSpinDisjointOriginalSphericalBoundaryProducts (actualSeamlessOriginalBoundaryHeight : Q→ℝ) PEmpty.{1} where
  room := PEmpty.elim
  openRoom := fun i=>i.elim
  height := PEmpty.elim
  heightPositive := fun i=>i.elim
  product := fun i=>i.elim
  sameOriginalHeight := fun i=>i.elim
  disjointRoom := fun x=>x.elim
  coversBoundary := fun _ h=>(one_ne_zero h).elim

private theorem actual_seamless_native_second_countability (b : Q→ℝ) :
    SecondCountableTopology (ActualSpinCompactHeightDouble b) := by
  let U : Set (Q×ℝ) := {x | |x.2|=b x.1}
  have h : SecondCountableTopology (U : Set (Q×ℝ)) := inferInstance
  exact h

theorem the_same_all_extreme_original_open_section_constructs_one_seamless_measured_spin_double_with_no_second_field_or_doubled_metric
    (P : ActualSpatialMetricAtlas Q) (F : ActualC30RMarkedSpinLift P)
    (cr : ∀p q x,x∈(P.chart p).source→x∈(P.chart q).source→
      ContDiffAt ℝ ∞ (fun y=>P.chart q ((P.chart p).symm y)) (P.chart p x))
    (sym : ∀p y,y∈(P.chart p).target→(P.metric p y).transpose=P.metric p y)
    (pos : ∀p y,y∈(P.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (P.metric p y) v)
    (hand : Q→ℝ) (hu : ∀q,hand q=1 ∨ hand q= -1)
    (mark : ∀p y,y∈(P.chart p).target→F.coframe p y=actualPhysicalOrientedSpinCoframe (hand p) (P.metric p y))
    {t R : Q→ℝ} {E Z : RestActualSpatialDivergenceField P}
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z) (G₁ : ActualHorizontalPairedFirstGeometry G) :
    let b : Q→ℝ := actualSeamlessOriginalBoundaryHeight
    let X := ActualSpinCompactHeightDouble b
    let U := actualSpinGenuineOriginalOpenHalfOfConstructedDouble b
    let Uo := actual_spin_the_true_signed_height_makes_the_genuine_positive_sheet_open b
    let e : U≃ₜ Q := actualSeamlessOriginalPositiveProjection
    let ρ := actualSpinTrueCompactHeightDoubleReflection b
    let s := actualSpinSignedCompactHeightDouble b
    letI : SecondCountableTopology X := actual_seamless_native_second_countability b
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    letI : Nonempty U := ⟨e.symm Classical.ofNonempty⟩
    letI : Nonempty X := ⟨(e.symm Classical.ofNonempty).val⟩
    (∀x,s x≠0) ∧
    ∃ (C : ActualSpatialMetricAtlas X) (S : ActualC30RMarkedSpinLift C) (m : X→ℝ)
      (chartpos : ∀p : U,C.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e P p)
      (grampos : ∀p : U,C.metric p.val=P.metric (e p)),
      ActualNativeSpatialIsometry C ρ ∧
      (∀p : U,C.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans
        (actualSpinOriginalChartInThePositiveHalf U Uo e P p) ∧ C.metric (ρ p.val)=P.metric (e p)) ∧
      (∀p q,ContDiffOn ℝ ∞ (C.transition p q) (C.spinOverlap p q)) ∧
      (∀p y,y∈(C.chart p).target → (C.metric p y).transpose=C.metric p y ∧
        ∀v : Tangent,v≠0→0<spinPhysicalQuadratic (C.metric p y) v) ∧
      (∀p : U,S.coframe p.val=F.coframe (e p) ∧ m p.val=hand (e p)) ∧
      (∀p q x : U,S.lift p.val q.val x.val=F.lift (e p) (e q) (e x)) ∧
      (∀p : U,m (ρ p.val)= -hand (e p)) ∧
      (∀x,m x=1 ∨ m x= -1) ∧
      (∀x y,y∈(C.chart x).target→S.coframe x y=actualPhysicalOrientedSpinCoframe (m x) (C.metric x y)) ∧
      Nonempty (ActualSpinBorelPartition C) ∧
      MeasurePreserving e (C.restrictOpen U Uo).volume P.volume ∧
      (let t₀ := actualSpinThresholdFromItsOneOriginalGaussBook e t
       let E' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e P chartpos grampos E
       let Z' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e P chartpos grampos Z
       ∃ G' : ActualUnreflectedPhysicalPairedGeometry (t₀ ∘ Subtype.val)
         (actualSpatialAtlasScalarCurvature C ∘ Subtype.val) E' Z',
         ∃ G₁' : ActualHorizontalPairedFirstGeometry G',∀p,
           G'.S p=G.S (e p) ∧ G'.sigma p=G.sigma (e p) ∧ G'.fE p=G.fE (e p) ∧
           G'.X p=G.X (e p) ∧ G'.db p=G.db (e p) ∧ G'.b p=G.b (e p) ∧ G₁'.K p=G₁.K (e p)) ∧
      letI : ChartedSpace SpaceModel X := C.actualSamePhysicalChartedSpace
      IsManifold CutModel ∞ X ∧
        (∀p,ContMDiffOn CutModel CutModel ∞ (C.chart p).symm (C.chart p).target) ∧
        ∀a : X→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ a → restActualSpatialWrittenSmooth C a := by
  classical
  intro b X U Uo e ρ s
  letI : SecondCountableTopology X := actual_seamless_native_second_countability b
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  letI : Nonempty U := ⟨e.symm Classical.ofNonempty⟩
  letI : Nonempty X := ⟨(e.symm Classical.ofNonempty).val⟩
  have inv (x : X) : ρ (ρ x)=x :=
    (actual_spin_the_real_reflection_swaps_open_sides_and_identifies_exactly_the_original_marked_zero_height
      b actualSeamlessOriginalBoundaryHeight_nonnegative x).1
  have flip (x : X) : s (ρ x)= -s x := rfl
  have nz (x : X) : s x≠0 := by
    intro z
    have e : |s x|=b x.val.1 := x.property
    rw [z,abs_zero] at e
    exact zero_ne_one e
  have sep : ∀x∈U,ρ x∉U := by
    intro x hx hx'
    have p : 0<s x := hx
    have n : 0<s (ρ x) := hx'
    rw [flip] at n
    linarith only [p,n]
  have all (x : X) : x∈U ∨ ρ x∈U := by
    by_cases h : 0<s x
    · exact .inl h
    · apply Or.inr
      change 0<s (ρ x)
      rw [flip]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) (nz x))
  let K : PEmpty.{1}→ActualSpinMetricDoubleRoom X := PEmpty.elim
  have only (x : X) (h : x∉U) (j : ρ x∉U) : False := (all x).elim h j
  obtain ⟨A,⟨iso⟩,hp,hn,reg,_⟩ :=
    actual_spin_the_one_original_metric_and_its_smooth_true_crossing_rooms_construct_the_doubled_atlas_and_its_actual_isometry
      U Uo e P cr ρ inv sep K (fun x h j=>(only x h j).elim)
      (fun i=>i.elim) (fun i=>i.elim) (fun i=>i.elim) (fun i=>i.elim)
  have shape (p : X) (y : SpaceModel) (hy : y∈(A.chart p).target) :
      (A.metric p y).transpose=A.metric p y ∧
      ∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v := by
    rcases all p with ph|nh
    · let q : U := ⟨p,ph⟩
      have tip := actual_spin_the_original_positive_chart_keeps_its_whole_written_target U Uo e P q
      change y∈(A.chart q.val).target at hy
      rw [(hp q).1,tip] at hy
      change (A.metric q.val y).transpose=A.metric q.val y ∧ _
      rw [(hp q).2]
      exact ⟨sym (e q) y hy,pos (e q) y hy⟩
    · let q : U := ⟨ρ p,nh⟩
      have qp : ρ q.val=p := inv p
      have ht : y∈(A.chart (ρ q.val)).target := qp.symm ▸ hy
      rw [(hn q).1,OpenPartialHomeomorph.trans_target] at ht
      have y' : y∈(P.chart (e q)).target :=
        (actual_spin_the_original_positive_chart_keeps_its_whole_written_target U Uo e P q) ▸ ht.1
      rw [←qp,(hn q).2]
      exact ⟨sym (e q) y y',pos (e q) y y'⟩
  obtain ⟨C,S,h,_,isoC,_,cp,cn,csm,cshape,coframe,lift,hn,mk,cf,_,part,last⟩ :=
    actual_spin_the_one_original_two_sheet_metric_supplies_the_exact_full_target_spin_mark_and_its_same_physical_isometry_in_all_unchanged_and_new_seam_rooms
      seamlessOriginalCollars actualSeamlessOriginalBoundaryHeight_nonnegative A
      (A.actual_genuine_smooth_overlap_point_reads_give_all_written_open_overlap_smoothness reg)
      (fun p y ht=>(shape p y ht).1) (fun p y ht=>(shape p y ht).2)
      (fun i=>i.elim) (fun i=>i.elim)
      e P F (fun p=>(hp p).1) (fun p=>(hp p).2) (fun p=>(hn p).1) (fun p=>(hn p).2) hand hu mark
  let d₁ (p : U) := (cp p).1
  let d₂ (p : U) := (cp p).2
  obtain ⟨vol,_,same,_⟩ :=
    actual_spin_the_true_positive_half_preserves_both_native_Gauss_currents_and_every_tested_divergence_integral
      Uo e P d₁ d₂ G G₁
  exact ⟨nz,C,S,h,d₁,d₂,isoC iso,cn,csm,cshape,coframe,lift,hn,mk,cf,part,vol,same,last⟩

#print axioms the_same_all_extreme_original_open_section_constructs_one_seamless_measured_spin_double_with_no_second_field_or_doubled_metric
end
end EMClassification.Tod3.SpinEnd
