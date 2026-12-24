import integration_tod3.SpinActualOneOriginalSphericalCollarBuildsTheExactAnnularReflectionAndItsWholePhysicalPositiveBandTogether
import integration_tod3.SpinActualEveryGenuineNewCrossingCoordinateReadsTheOriginalDoubledMetricWithoutAnIndependentGramOrTransitionInput

/-! Use exactly the old disjoint spherical collar products of the
true original boundary. With the fixed actual radial height these
give the whole doubled crossing charts and their physical Gram from
the existing metric. The old two half metrics stay literally in
their own charts. All the geometric inputs used in spin-double
assembly are now derived together; there is no separate choice of
seam inversion, new Gram, shifted angle, or artificial seam anchor. -/
namespace EMClassification.Tod3.SpinEnd
open Set Function Filter Topology Matrix MeasureTheory Tod4 SpinClifford
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11600000

variable {X I : Type*} [TopologicalSpace X]

structure ActualSpinDisjointOriginalSphericalBoundaryProducts (b : X→ℝ) (I : Type*) where
  room : I→Set X
  openRoom : ∀ i, IsOpen (room i)
  height : I→ℝ
  heightPositive : ∀ i,0<height i
  product : ∀ i, (room i)≃ₜ ActualEndUnitSphere × Ico (0:ℝ) (height i)
  sameOriginalHeight : ∀ i (x : room i),(product i x).2.val=b x.val
  disjointRoom : Pairwise (fun i j => Disjoint (room i) (room j))
  coversBoundary : ∀ x,b x=0 → ∃ i,x∈room i

namespace ActualSpinDisjointOriginalSphericalBoundaryProducts

def actualOldSeamAnchor {b : X→ℝ} (B : ActualSpinDisjointOriginalSphericalBoundaryProducts b I) (i : I) : B.room i :=
  (B.product i).symm ⟨⟨endUnitAxis 0,by simpa only [Metric.mem_sphere,dist_zero_right] using
    EMClassification.Tod3.Recovery.actual_recovery_end_axis_norm 0⟩,⟨0,le_rfl,B.heightPositive i⟩⟩

theorem actualOldSeamAnchor_is_zero {b : X→ℝ} (B : ActualSpinDisjointOriginalSphericalBoundaryProducts b I) (i : I) :
    b (B.actualOldSeamAnchor i).val=0 := by
  rw [←B.sameOriginalHeight i (B.actualOldSeamAnchor i)]
  unfold actualOldSeamAnchor
  rw [(B.product i).apply_symm_apply]

def actualSignedSeamAnchor {b : X→ℝ} (B : ActualSpinDisjointOriginalSphericalBoundaryProducts b I)
    (bn : ∀ x,0≤b x) (i : I) : ActualSpinCompactHeightDouble b :=
  actualSpinOriginalToCompactHeightDouble b bn (B.actualOldSeamAnchor i).val

def actualRegisteredCrossingChart {b : X→ℝ} (B : ActualSpinDisjointOriginalSphericalBoundaryProducts b I)
    (bn : ∀ x,0≤b x) (i : I) : OpenPartialHomeomorph (ActualSpinCompactHeightDouble b) SpaceModel :=
  Classical.choose (actual_spin_one_true_original_spherical_collar_produces_its_own_reflection_inversion_and_the_entire_positive_band_without_a_second_collar
    b (B.room i) (B.openRoom i) (B.height i) (B.heightPositive i) (B.product i) (B.sameOriginalHeight i)
    ⟨B.actualSignedSeamAnchor bn i,(B.actualOldSeamAnchor i).property⟩)

theorem actualRegisteredCrossingChart_has_all_the_same_original_collar_rows
    {b : X→ℝ} (B : ActualSpinDisjointOriginalSphericalBoundaryProducts b I) (bn : ∀ x,0≤b x) (i : I) :
    let P := actualSpinGenuineOriginalOpenHalfOfConstructedDouble b
    let e := B.actualRegisteredCrossingChart bn i
    let ρ := actualSpinTrueCompactHeightDoubleReflection b
    e.source=actualSpinCompactDoubleNeighbourhoodOverOneOriginalProduct b (B.room i) ∧ e.target=({0}ᶜ:Set SpaceModel) ∧
    (∀ x∈e.source,ρ x∈e.source) ∧ (∀ x∈e.source,e x≠0) ∧
    (∀ x∈e.source,e (ρ x)=((‖e x‖^2)⁻¹:ℝ) • e x) ∧
    Nonempty ((Subtype.val : P→ActualSpinCompactHeightDouble b) ⁻¹' e.source : Set P) ∧
    Nonempty (((Subtype.val : P→ActualSpinCompactHeightDouble b) ⁻¹' e.source : Set P) ≃ₜ
      ActualEndUnitSphere × Ioo (0:ℝ) (B.height i)) :=
  Classical.choose_spec (actual_spin_one_true_original_spherical_collar_produces_its_own_reflection_inversion_and_the_entire_positive_band_without_a_second_collar
    b (B.room i) (B.openRoom i) (B.height i) (B.heightPositive i) (B.product i) (B.sameOriginalHeight i)
    ⟨B.actualSignedSeamAnchor bn i,(B.actualOldSeamAnchor i).property⟩)

theorem actual_the_same_original_metric_and_true_spherical_products_select_the_exact_crossing_Gram_charts_while_preserving_both_original_metric_halves
    {b : X→ℝ} (B : ActualSpinDisjointOriginalSphericalBoundaryProducts b I) (bn : ∀ x,0≤b x)
    [MeasurableSpace (ActualSpinCompactHeightDouble b)] [BorelSpace (ActualSpinCompactHeightDouble b)]
    [Nonempty (ActualSpinCompactHeightDouble b)] [SecondCountableTopology (ActualSpinCompactHeightDouble b)]
    (A : ActualSpatialMetricAtlas (ActualSpinCompactHeightDouble b))
    (old : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀ p y,y∈(A.chart p).target → (A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target → ∀ v : Tangent,v≠0 → 0<spinPhysicalQuadratic (A.metric p y) v)
    (toOld : ∀ i p x,x∈(B.actualRegisteredCrossingChart bn i).source → x∈(A.chart p).source →
      ContDiffAt ℝ ∞ (A.chart p ∘ (B.actualRegisteredCrossingChart bn i).symm) (B.actualRegisteredCrossingChart bn i x))
    (fromOld : ∀ i p x,x∈(B.actualRegisteredCrossingChart bn i).source → x∈(A.chart p).source →
      ContDiffAt ℝ ∞ (B.actualRegisteredCrossingChart bn i ∘ (A.chart p).symm) (A.chart p x)) :
    let o := B.actualSignedSeamAnchor bn
    let s := actualSpinSignedCompactHeightDouble b
    ∃ C : ActualSpatialMetricAtlas (ActualSpinCompactHeightDouble b), C.volume=A.volume ∧
      (∀ x,s x≠0 → C.chart x=A.chart x ∧ C.metric x=A.metric x) ∧
      (∀ i,C.chart (o i)=B.actualRegisteredCrossingChart bn i ∧
        C.metric (o i)=actualSpinOriginalGramInNewCrossingCoordinates A (B.actualRegisteredCrossingChart bn i)) ∧
      (∀ i x,s x=0 → x∈(C.chart (o i)).source → C.chart x=C.chart (o i) ∧ C.metric x=C.metric (o i)) ∧
      (∀ x,s x=0 → ∃ i,x∈(C.chart (o i)).source) ∧
      Pairwise (fun i j => Disjoint (C.chart (o i)).source (C.chart (o j)).source) ∧
      (∀ p q,ContDiffOn ℝ ∞ (C.transition p q) (C.spinOverlap p q)) ∧
      ∀ i y,y∈(C.chart (o i)).target → (C.metric (o i) y).transpose=C.metric (o i) y ∧
        ∀ v : Tangent,v≠0 → 0<spinPhysicalQuadratic (C.metric (o i) y) v := by
  intro o s
  let e := B.actualRegisteredCrossingChart bn
  obtain ⟨R,charts,grams⟩ := actual_spin_any_genuine_smooth_extra_coordinate_automatically_gets_its_own_old_doubled_Gram_all_jets_and_both_metric_changes
    A e old toOld fromOld
  have cap := fun i => B.actualRegisteredCrossingChart_has_all_the_same_original_collar_rows bn i
  have src (i : I) : (R.chart i).source=actualSpinCompactDoubleNeighbourhoodOverOneOriginalProduct b (B.room i) := by
    rw [charts]
    exact (cap i).1
  have cover (x : ActualSpinCompactHeightDouble b) (hx : s x=0) : ∃ i,x∈(R.chart i).source := by
    have xz : b x.val.1=0 := by change x.val.2=0 at hx; rw [←x.property,hx,abs_zero]
    obtain ⟨i,hi⟩ := B.coversBoundary _ xz
    exact ⟨i,(src i).symm ▸ hi⟩
  have own (i : I) : s (o i)=0 ∧ o i∈(R.chart i).source :=
    ⟨B.actualOldSeamAnchor_is_zero i,(src i).symm ▸ (B.actualOldSeamAnchor i).property⟩
  have sep : Pairwise (fun i j => Disjoint (R.chart i).source (R.chart j).source) := by
    intro i j hij
    rw [src i,src j]
    exact Set.disjoint_left.mpr (fun _ h₁ h₂ => Set.disjoint_left.mp (B.disjointRoom hij) h₁ h₂)
  obtain ⟨C,vol,out,atSeam,atAll,all,disj,smooth⟩ :=
    actual_spin_the_same_doubled_atlas_keeps_both_literal_old_halves_and_chooses_each_genuine_unique_spherical_chart_on_its_own_seam
      A R s o old cover own sep
  refine ⟨C,vol,out,?_,atAll,all,disj,smooth,?_⟩
  · intro i
    exact ⟨(atSeam i).1.trans (congrFun charts i),(atSeam i).2.trans (grams i)⟩
  · intro i y hy
    rw [(atSeam i).1] at hy
    rw [(atSeam i).2]
    exact actual_spin_the_single_native_positive_definite_metric_remains_symmetric_and_strictly_positive_in_every_new_genuine_crossing_coordinate R sym pos i y hy

#print axioms ActualSpinDisjointOriginalSphericalBoundaryProducts.actualRegisteredCrossingChart_has_all_the_same_original_collar_rows
#print axioms ActualSpinDisjointOriginalSphericalBoundaryProducts.actual_the_same_original_metric_and_true_spherical_products_select_the_exact_crossing_Gram_charts_while_preserving_both_original_metric_halves
end ActualSpinDisjointOriginalSphericalBoundaryProducts
end
end EMClassification.Tod3.SpinEnd
