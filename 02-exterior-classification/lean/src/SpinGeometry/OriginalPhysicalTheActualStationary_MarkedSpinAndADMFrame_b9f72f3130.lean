import C30RSeatSpin.OriginalPhysicalOriginalFiniteCutAndItsRealSphereFramesAutomaticallyProduceTheWholeMarkedSpinLift
import integration_tod3.RestActualOriginalTruncatedSpinCore

/-! The actual stationary orbit carrier, not an abstract simply
connected replacement, is the input of the genuine finite-cut
relative homology and marked Spin construction. Its simple
connectivity is read from the same actual smooth original product
and the original DOC theorem. The native angle is the very same S²
in each physically registered endpoint chart. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinClifford PairedGeometry RestHarmonic SpatialChartCovariance
open StationaryRicci ChartCovariance
open CategoryTheory Limits
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false

universe u v w
variable {M : Type u} {S : Type v} {I : Type w} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

variable (H : ClassificationInput (M:=M) (S:=S))

local notation "Q" => (OrbitSpace H.flow H.outside)

theorem the_original_stationary_orbit_quotient_itself_has_zero_relative_mod_two_second_group_on_its_own_actual_compact_spherical_cut
    (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (C : I→ActualTopologicalProductCollar Q ActualEndUnitSphere) (b : I→ℝ)
    (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set Q) ((C j).U : Set Q))) (J : Finset I)
    (actualCompact : IsCompact (actualCollarTruncationCore C b J)) :
    IsZero (originalRelativeSingularH2 (nativeActualCoreBoundary C b J)) := by
  letI : T2Space Q := H.actualOutsideOrbitT2
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  letI : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace (H:=SpaceModel) _
  letI : SimplyConnectedSpace Q := rest_mass_actual_original_B_simply_connected H τ D
  letI : Fact (Module.finrank ℝ SpaceModel=2+1) := ⟨by simp [SpaceModel]⟩
  let x : ActualEndUnitSphere := ⟨endUnitAxis 0,by
    simpa only [Metric.mem_sphere,dist_zero_right] using Recovery.actual_recovery_end_axis_norm 0⟩
  letI : SimplyConnectedSpace ActualEndUnitSphere :=
    actual_spin_simple_connectivity_of_the_true_angular_sphere_with_its_two_real_stereographic_windows 2 (by decide) x
  exact the_same_original_compact_cut_with_its_own_spherical_boundary_has_zero_true_relative_second_singular_homology
    C b hb sep J actualCompact

theorem the_original_unreplaced_stationary_quotient_and_its_genuine_spherical_end_frames_produce_the_whole_original_spin_and_the_registered_uncut_ADM_frame
    (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (A : ActualSpatialMetricAtlas Q) (o : RestActualSpatialClosedOrientedTwo A)
    (C : I→ActualTopologicalProductCollar Q ActualEndUnitSphere) (b : I→ℝ)
    (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set Q) ((C j).U : Set Q))) (J : Finset I)
    (actualCompact : IsCompact (actualCollarTruncationCore C b J))
    (p : J→Q)
    (sameCut : ∀i : J,∀ y : ActualEndUnitSphere,
      ((C i.val).coordinates.symm (y,⟨b i.val,hb i.val⟩)).val∈(A.chart (p i)).source)
    (connected : ∀p,SimplyConnectedSpace (A.chart p).source)
    (unit : ∀p y,y∈(A.chart p).target → o.sign p y*o.sign p y=1)
    (sym : ∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (diff : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (ADMpoint : Q) :
    ∃ W : ActualC30RMarkedSpinLift A,
      (∀p y,W.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y)) ∧
      Nonempty (ActualGenuineWholeTailSpinFrame W (A.chart ADMpoint)) := by
  letI : T2Space Q := H.actualOutsideOrbitT2
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  letI : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace (H:=SpaceModel) _
  letI : SimplyConnectedSpace Q := rest_mass_actual_original_B_simply_connected H τ D
  letI : Fact (Module.finrank ℝ SpaceModel=2+1) := ⟨by simp [SpaceModel]⟩
  let x : ActualEndUnitSphere := ⟨endUnitAxis 0,by
    simpa only [Metric.mem_sphere,dist_zero_right] using Recovery.actual_recovery_end_axis_norm 0⟩
  letI : SimplyConnectedSpace ActualEndUnitSphere :=
    actual_spin_simple_connectivity_of_the_true_angular_sphere_with_its_two_real_stereographic_windows 2 (by decide) x
  -- Lift only the type universe, keeping the very same physical angle,
  -- depth, source, cut, and source-chart point.
  let Y := ULift.{u} ActualEndUnitSphere
  let e : Y ≃ₜ ActualEndUnitSphere := Homeomorph.ulift
  letI : CompactSpace Y := e.symm.compactSpace
  letI : SimplyConnectedSpace Y := actual_simply_connected_retract e e.symm e.continuous e.symm.continuous e.symm_apply_apply
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y := e.symm.chartedSpace
  let C' : I→ActualTopologicalProductCollar Q Y := fun i=> {
    U := (C i).U
    lower := (C i).lower
    coordinates := (C i).coordinates.trans (e.symm.prodCongr (Homeomorph.refl _))
    closedTail := (C i).closedTail }
  have hb' : ∀ i,(C' i).lower<b i := hb
  have sep' : Pairwise (fun i j=>Disjoint ((C' i).U : Set Q) ((C' j).U : Set Q)) := sep
  have compact' : IsCompact (actualCollarTruncationCore C' b J) := actualCompact
  have same' : ∀ (i : J) (y : Y),
      actualOriginalCutSphereInItsUnchangedPhysicalCarrier C' b hb' sep' J i y∈(A.chart (p i)).source := by
    intro i y
    rw [the_original_cut_sphere_uses_exactly_its_own_old_original_point_without_replacing_the_physical_section]
    change ((C i.val).coordinates.symm (e y,⟨b i.val,hb i.val⟩)).val∈(A.chart (p i)).source
    exact sameCut i (e y)
  exact the_same_genuine_original_compact_cut_and_its_registered_sphere_frames_supply_the_entire_physical_spin_lift_and_its_original_uncut_ADM_frame
    C' b hb' sep' J compact' p same' connected unit sym pos diff ADMpoint

#print axioms the_original_stationary_orbit_quotient_itself_has_zero_relative_mod_two_second_group_on_its_own_actual_compact_spherical_cut
#print axioms the_original_unreplaced_stationary_quotient_and_its_genuine_spherical_end_frames_produce_the_whole_original_spin_and_the_registered_uncut_ADM_frame
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
