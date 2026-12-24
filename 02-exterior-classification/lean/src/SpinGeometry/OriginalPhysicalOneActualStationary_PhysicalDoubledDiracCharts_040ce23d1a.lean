import C30RSeatSpin.OriginalPhysicalTheActualStationaryQuotientAndItsTrueSphericalCutSupplyItsOriginalMarkedSpinAndADMFrame
import C30RSeatSpin.OriginalPhysicalTheSameMarkedSpinAtlasHasItsOneOriginalHandThroughoutEveryEntireConnectedChartTarget
import integration_tod3.SpinActualTheSameOriginalSpinLiftOnTheActualTwoSheetMetricAndItsOwnSphericalBoundaryProductsConstructsTheWholePhysicalDoubleR3

/-! The same original stationary quotient supplies the single Spin lift
consumed by the genuine signed physical double. The whole ADM frame is
kept on that copy. The target chart hands are the old physical orientation
marks, not a separately selected sign or Spin datum. No hypothesis about
relative homology, Spin existence on either sheet, or connected coordinate
overlaps is used. -/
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

theorem the_same_original_stationary_orbit_truncation_and_true_spherical_crossings_supply_one_uncut_ADM_spin_frame_and_the_whole_genuine_physical_dirac_double
    (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (P : ActualSpatialMetricAtlas Q) (o : RestActualSpatialClosedOrientedTwo P)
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
    let σ : Q→ℝ := fun p=>o.sign p (P.chart p p)
    ∃ (F : ActualC30RMarkedSpinLift P)
      (C : ActualSpatialMetricAtlas (ActualSpinCompactHeightDouble b)) (W : ActualC30RMarkedSpinLift C)
      (mark : ActualSpinCompactHeightDouble b→ℝ),
      Nonempty (ActualGenuineWholeTailSpinFrame F (P.chart ADMpoint)) ∧
      C.volume=A.volume ∧
      (ActualNativeSpatialIsometry A ρ → ActualNativeSpatialIsometry C ρ) ∧
      (∀x,actualSpinSignedCompactHeightDouble b x=0→∃i,
        x∈(rooms.actualRegisteredCrossingChart bn i).source ∧ C.chart x=rooms.actualRegisteredCrossingChart bn i ∧
          C.metric x=actualSpinOriginalGramInNewCrossingCoordinates A (rooms.actualRegisteredCrossingChart bn i)) ∧
      (∀p : U,C.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e P p ∧ C.metric p.val=P.metric (e p)) ∧
      (∀p : U,C.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans (actualSpinOriginalChartInThePositiveHalf U Uo e P p) ∧ C.metric (ρ p.val)=P.metric (e p)) ∧
      (∀p q,ContDiffOn ℝ ∞ (C.transition p q) (C.spinOverlap p q)) ∧
      (∀p y,y∈(C.chart p).target → (C.metric p y).transpose=C.metric p y ∧
        ∀v : Tangent,v≠0 → 0<spinPhysicalQuadratic (C.metric p y) v) ∧
      (∀p : U,W.coframe p.val=F.coframe (e p) ∧ mark p.val=σ (e p)) ∧
      (∀p q x : U,W.lift p.val q.val x.val=F.lift (e p) (e q) (e x)) ∧
      (∀p : U,mark (ρ p.val)= -σ (e p)) ∧
      (∀x,mark x=1 ∨ mark x= -1) ∧
      (∀x y,y∈(C.chart x).target → W.coframe x y=actualPhysicalOrientedSpinCoframe (mark x) (C.metric x y)) ∧
      C.volume {x : ActualSpinCompactHeightDouble b | actualSpinSignedCompactHeightDouble b x=0}=0 ∧
      Nonempty (ActualSpinBorelPartition C) ∧
      letI : ChartedSpace SpaceModel (ActualSpinCompactHeightDouble b) := C.actualSamePhysicalChartedSpace
      IsManifold CutModel ∞ (ActualSpinCompactHeightDouble b) ∧
        (∀p,ContMDiffOn CutModel CutModel ∞ (C.chart p).symm (C.chart p).target) ∧
        ∀a : ActualSpinCompactHeightDouble b→ℝ,
          ContMDiff CutModel 𝓘(ℝ) ∞ a → restActualSpatialWrittenSmooth C a := by
  intro U Uo ρ e hp hm hn hnm σ
  obtain ⟨F,face,whole⟩:=
    the_original_unreplaced_stationary_quotient_and_its_genuine_spherical_end_frames_produce_the_whole_original_spin_and_the_registered_uncut_ADM_frame
      H τ D P o C₀ d lower sep J actCompact p₀ sameCut connected unit symP posP diff ADMpoint
  obtain ⟨sig,exactHand⟩:=
    the_same_native_spin_lift_is_written_on_every_whole_physical_chart_with_its_already_selected_actual_centre_orientation
      o F connected unit face
  obtain ⟨C,W,mark,statement⟩:=
    actual_spin_the_one_original_two_sheet_metric_supplies_the_exact_full_target_spin_mark_and_its_same_physical_isometry_in_all_unchanged_and_new_seam_rooms
      rooms bn A old sym pos toOld fromOld e P F hp hm hn hnm σ sig exactHand
  exact ⟨F,C,W,mark,whole,statement⟩

#print axioms the_same_original_stationary_orbit_truncation_and_true_spherical_crossings_supply_one_uncut_ADM_spin_frame_and_the_whole_genuine_physical_dirac_double
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
