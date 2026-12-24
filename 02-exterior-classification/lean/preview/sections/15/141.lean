import C30RSeatSpin.OriginalPhysicalOneActualStationaryCutSuppliesBothItsUncutADMSpinAndTheSameGenuinePhysicalDoubledDiracCharts
import integration_tod3.SpinActualTheSameOriginalGaussBookIsIntegratedAgainstTheExactPhysicalVolumeOfTheTruePositiveHalf
import integration_tod3.SpinActualTheGenuineNullCompactSeamAndTheSameMetricIsometryProduceTheWholePhysicalDoubleMeasureSplit

/-! The original Spin lift, the metric double, and the full original
positive Gauss and Killing fields no longer enter as different choices.
The old physical half keeps its volume, its own metric derivatives
and its two unreflected Maxwell fields. The copy is used only through
the actual physical metric isometry and the actual split of its volume. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Matrix MeasureTheory
open Tod4 SpinClifford SpinEnd PairedGeometry RestHarmonic SpatialChartCovariance
open StationaryRicci ChartCovariance
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

universe u v w s t
variable {M : Type u} {S : Type v} {J₀ : Type w} {X : Type s} {I : Type t}
  [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

variable (H : ClassificationInput (M:=M) (S:=S))

local notation "Q" => (OrbitSpace H.flow H.outside)

theorem the_same_actual_stationary_cut_already_supplies_its_dirac_spin_double_the_exact_measures_and_its_same_unreflected_Gauss_and_Killing_book
    (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    [MeasurableSpace Q] [BorelSpace Q] [Nonempty Q] [SecondCountableTopology Q]
    (P : ActualSpatialMetricAtlas Q) (o : RestActualSpatialClosedOrientedTwo P)
    {tG RG : Q→ℝ} {E Z : RestActualSpatialDivergenceField P}
    (G : ActualUnreflectedPhysicalPairedGeometry tG RG E Z) (G₁ : ActualHorizontalPairedFirstGeometry G)
    (C₀ : J₀→ActualTopologicalProductCollar Q ActualEndUnitSphere) (d : J₀→ℝ)
    (lower : ∀i,(C₀ i).lower<d i)
    (sep : Pairwise (fun i j=>Disjoint ((C₀ i).U : Set Q) ((C₀ j).U : Set Q))) (J : Finset J₀)
    (actCompact : IsCompact (actualCollarTruncationCore C₀ d J)) (p₀ : J→Q)
    (sameCut : ∀i : J,∀ y : ActualEndUnitSphere,
      ((C₀ i.val).coordinates.symm (y,⟨d i.val,lower i.val⟩)).val∈(P.chart (p₀ i)).source)
    (connected : ∀p,SimplyConnectedSpace (P.chart p).source)
    (unit : ∀p y,y∈(P.chart p).target→ o.sign p y*o.sign p y=1)
    (symP : ∀p y,y∈(P.chart p).target→∀i j,P.metric p y i j=P.metric p y j i)
    (posP : ∀p y,y∈(P.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (P.metric p y) v)
    (diff : ∀p q,ContDiffOn ℝ ∞ (P.transition p q) (P.spinOverlap p q))
    (ADMpoint : Q)
    {b : X→ℝ} [Fintype I] (rooms : ActualSpinDisjointOriginalSphericalBoundaryProducts b I) (bn : ∀x,0≤b x)
    [MeasurableSpace (ActualSpinCompactHeightDouble b)] [BorelSpace (ActualSpinCompactHeightDouble b)]
    [Nonempty (ActualSpinCompactHeightDouble b)] [SecondCountableTopology (ActualSpinCompactHeightDouble b)]
    [Nonempty (actualSpinGenuineOriginalOpenHalfOfConstructedDouble b)]
    (A : ActualSpatialMetricAtlas (ActualSpinCompactHeightDouble b))
    (old : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀p y,y∈(A.chart p).target → (A.metric p y).transpose=A.metric p y)
    (pos : ∀p y,y∈(A.chart p).target → ∀v : Tangent,v≠0 → 0<spinPhysicalQuadratic (A.metric p y) v)
    (toOld : ∀i p x,x∈(rooms.actualRegisteredCrossingChart bn i).source → x∈(A.chart p).source →
      ContDiffAt ℝ ∞ (A.chart p ∘ (rooms.actualRegisteredCrossingChart bn i).symm) (rooms.actualRegisteredCrossingChart bn i x))
    (fromOld : ∀i p x,x∈(rooms.actualRegisteredCrossingChart bn i).source → x∈(A.chart p).source →
      ContDiffAt ℝ ∞ (rooms.actualRegisteredCrossingChart bn i ∘ (A.chart p).symm) (A.chart p x)) :
    let U := actualSpinGenuineOriginalOpenHalfOfConstructedDouble b
    let Uo := actual_spin_the_true_signed_height_makes_the_genuine_positive_sheet_open b
    let ρ := actualSpinTrueCompactHeightDoubleReflection b
    (e : U ≃ₜ Q) →
    (∀p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e P p) →
    (∀p : U,A.metric p.val=P.metric (e p)) →
    (∀p : U,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans (actualSpinOriginalChartInThePositiveHalf U Uo e P p)) →
    (∀p : U,A.metric (ρ p.val)=P.metric (e p)) →
    ActualNativeSpatialIsometry A ρ →
    let σ : Q→ℝ := fun p=>o.sign p (P.chart p p)
    ∃ (F : ActualC30RMarkedSpinLift P)
      (C : ActualSpatialMetricAtlas (ActualSpinCompactHeightDouble b)) (W : ActualC30RMarkedSpinLift C)
      (mark : ActualSpinCompactHeightDouble b→ℝ)
      (chartpos : ∀p : U,C.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e P p)
      (grampos : ∀p : U,C.metric p.val=P.metric (e p)),
      let R₀ := actualSpatialAtlasScalarCurvature C
      let t₀ := actualSpinThresholdFromItsOneOriginalGaussBook e tG
      let E' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e P chartpos grampos E
      let Z' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e P chartpos grampos Z
      let s₀ := actualSpinSignedCompactHeightDouble b
      let V := {x | s₀ x<0}
      Nonempty (ActualGenuineWholeTailSpinFrame F (P.chart ADMpoint)) ∧
      ActualNativeSpatialIsometry C ρ ∧ C.volume=A.volume ∧
      (∀x,s₀ x=0→∃i,x∈(rooms.actualRegisteredCrossingChart bn i).source ∧
        C.chart x=rooms.actualRegisteredCrossingChart bn i ∧
          C.metric x=actualSpinOriginalGramInNewCrossingCoordinates A (rooms.actualRegisteredCrossingChart bn i)) ∧
      (∀p : U,C.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans (actualSpinOriginalChartInThePositiveHalf U Uo e P p) ∧ C.metric (ρ p.val)=P.metric (e p)) ∧
      (∀p q,ContDiffOn ℝ ∞ (C.transition p q) (C.spinOverlap p q)) ∧
      (∀p y,y∈(C.chart p).target → (C.metric p y).transpose=C.metric p y ∧
        ∀v : Tangent,v≠0 → 0<spinPhysicalQuadratic (C.metric p y) v) ∧
      (∀p : U,W.coframe p.val=F.coframe (e p) ∧ mark p.val=σ (e p)) ∧
      (∀p q x : U,W.lift p.val q.val x.val=F.lift (e p) (e q) (e x)) ∧
      (∀p : U,mark (ρ p.val)= -σ (e p)) ∧
      (∀x,mark x=1 ∨ mark x= -1) ∧
      (∀x y,y∈(C.chart x).target → W.coframe x y=actualPhysicalOrientedSpinCoframe (mark x) (C.metric x y)) ∧
      C.volume {x | s₀ x=0}=0 ∧
      (∀x,R₀ (ρ x)=R₀ x) ∧
      IsOpen V ∧ Disjoint U V ∧ V=ρ '' U ∧ IsPreconnected U ∧ IsPreconnected V ∧
      closure (U∪V)=univ ∧ C.volume.restrict U+C.volume.restrict V=C.volume ∧
      MeasurePreserving ρ (C.volume.restrict U) (C.volume.restrict V) ∧
      Nonempty (ActualSpinBorelPartition C) ∧
      MeasurePreserving e (C.restrictOpen U Uo).volume P.volume ∧
      (∀x∉U,t₀ x=0) ∧
      (∃ G' : ActualUnreflectedPhysicalPairedGeometry (t₀ ∘ Subtype.val) (R₀ ∘ Subtype.val) E' Z',
        ∃ G₁' : ActualHorizontalPairedFirstGeometry G', ∀ p,
          G'.S p=G.S (e p) ∧ G'.sigma p=G.sigma (e p) ∧ G'.fE p=G.fE (e p) ∧
          G'.X p=G.X (e p) ∧ G'.db p=G.db (e p) ∧ G'.b p=G.b (e p) ∧ G₁'.K p=G₁.K (e p)) ∧
      letI : ChartedSpace SpaceModel (ActualSpinCompactHeightDouble b) := C.actualSamePhysicalChartedSpace
      IsManifold CutModel ∞ (ActualSpinCompactHeightDouble b) ∧
        (∀p,ContMDiffOn CutModel CutModel ∞ (C.chart p).symm (C.chart p).target) ∧
        ∀a : ActualSpinCompactHeightDouble b→ℝ,
          ContMDiff CutModel 𝓘(ℝ) ∞ a → restActualSpatialWrittenSmooth C a := by
  intro U Uo ρ e hp hm hn hnm Ah σ
  obtain ⟨F,C,W,mark,frame,volume,toIso,cross,posC,negC,sm,gram,frameC,liftC,handCopy,handW,coframe,zero,Bor,written⟩ :=
    the_same_original_stationary_orbit_truncation_and_true_spherical_crossings_supply_one_uncut_ADM_spin_frame_and_the_whole_genuine_physical_dirac_double
      H τ D P o C₀ d lower sep J actCompact p₀ sameCut connected unit symP posP diff ADMpoint
        rooms bn A old sym pos toOld fromOld e hp hm hn hnm
  let chartpos (p : U) := (posC p).1
  let grampos (p : U) := (posC p).2
  let R₀ := actualSpatialAtlasScalarCurvature C
  have CI : ActualNativeSpatialIsometry C ρ := toIso Ah
  have rc : ∀x,R₀ (ρ x)=R₀ x := by
    intro x
    exact CI.actual_own_scalar_is_reflected_metric_invariant
      (fun p y h=>(gram p y h).1) (fun p y h=>(gram p y h).2) x
  let s₀ := actualSpinSignedCompactHeightDouble b
  have sCont : Continuous s₀ := continuous_snd.comp continuous_subtype_val
  have anti : ∀x,s₀ (ρ x)= -s₀ x := fun _=>rfl
  letI : SimplyConnectedSpace Q := rest_mass_actual_original_B_simply_connected H τ D
  have im : (fun q:Q=>(e.symm q).val) '' (univ:Set Q) = (U : Set (ActualSpinCompactHeightDouble b)) := by
    ext x
    constructor
    · rintro ⟨q,_,rfl⟩
      exact (e.symm q).property
    · intro h
      exact ⟨e ⟨x,h⟩,mem_univ _,congrArg Subtype.val (e.symm_apply_apply ⟨x,h⟩)⟩
  have preU : IsPreconnected (U : Set (ActualSpinCompactHeightDouble b)) := by
    rw [←im]
    exact isPreconnected_univ.image _ (continuous_subtype_val.comp e.symm.continuous).continuousOn
  obtain ⟨_,vopen,up,vp,disj,vi,pre,dense,split,mp⟩:=
    actual_spin_the_signed_original_double_and_its_true_isometry_produce_both_open_half_measures_and_the_dense_full_support
      (A:=C) s₀ sCont ρ CI anti zero preU
  obtain ⟨gvol,tOff,gmatch,tested⟩:=
    actual_spin_the_true_positive_half_preserves_both_native_Gauss_currents_and_every_tested_divergence_integral
      Uo e P chartpos grampos G G₁
  exact ⟨F,C,W,mark,chartpos,grampos,frame,CI,volume,cross,negC,sm,gram,frameC,liftC,handCopy,handW,coframe,
    zero,rc,vopen,disj,vi,up,vp,dense,split,mp,Bor,gvol,tOff,gmatch,written⟩

#print axioms the_same_actual_stationary_cut_already_supplies_its_dirac_spin_double_the_exact_measures_and_its_same_unreflected_Gauss_and_Killing_book
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
