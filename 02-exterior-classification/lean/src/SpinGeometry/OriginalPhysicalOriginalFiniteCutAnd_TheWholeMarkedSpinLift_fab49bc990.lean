import C30RSeatSpin.OriginalPhysicalActualSimplyConnectedCompactCutItselfHasZeroRelativeSecondHomology
import C30RSeatSpin.OriginalPhysicalCutAndItsSmoothLiftKeepTheEntireSameADMHarmonicFrame

/-! C30R L4493–4505 applied to the literal original finite cut and
registered spherical frame charts. Its own mod-two boundary cycles
generate the ordinary degree-two classes. The native smooth physical
spin lift and its distinguished whole ADM chart therefore need no
independent relative group, cap-surjectivity, or triangulation premise. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Topology Tod4 SpinClifford PairedGeometry RestHarmonic SpatialChartCovariance
open CategoryTheory Limits
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
  [ChartedSpace SpaceModel M] [SimplyConnectedSpace M]
variable {A : ActualSpatialMetricAtlas M} {o : RestActualSpatialClosedOrientedTwo A}

theorem the_original_boundary_spheres_generate_every_real_mod_two_second_singular_class_of_their_own_compact_truncation
    {Y : Type u} {I : Type v} [TopologicalSpace Y] [CompactSpace Y] [SimplyConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    (C : I→ActualTopologicalProductCollar M Y) (b : I→ℝ)
    (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set M) ((C j).U : Set M))) (J : Finset I)
    (actualCompact : IsCompact (actualCollarTruncationCore C b J)) :
    let K := Set.Elem (actualCollarTruncationCore C b J)
    let B := nativeActualCoreBoundary C b J
    ∀ z : NativeChain K 2,nativeDel2 K z=0→
      ∃ (u : NativeChain B 2) (w : NativeChain K 3),nativeDel2 B u=0 ∧
        z=nativeSubspacePush B 2 u+nativeDel3 K w := by
  intro K B z hz
  have rel : IsZero (originalRelativeSingularH2 B) :=
    the_same_original_compact_cut_with_its_own_spherical_boundary_has_zero_true_relative_second_singular_homology
      C b hb sep J actualCompact
  have h := (actual_second_relative_singular_homology_vanishes_iff_its_unchanged_low_degree_native_complex_is_exact B).1 rel
  obtain ⟨u,uc,w,eq⟩:=native_boundary_cycles_cover_absolute_two_classes_of_the_same_pair B h z hz
  exact ⟨u,w,uc,eq⟩

theorem the_same_genuine_original_compact_cut_and_its_registered_sphere_frames_supply_the_entire_physical_spin_lift_and_its_original_uncut_ADM_frame
    {Y : Type u} {I : Type v} [TopologicalSpace Y] [CompactSpace Y] [SimplyConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    (C : I→ActualTopologicalProductCollar M Y) (b : I→ℝ)
    (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set M) ((C j).U : Set M))) (J : Finset I)
    (actualCompact : IsCompact (actualCollarTruncationCore C b J))
    (p : J→M)
    (sameCut : ∀i y,actualOriginalCutSphereInItsUnchangedPhysicalCarrier C b hb sep J i y∈(A.chart (p i)).source)
    (connected : ∀p,SimplyConnectedSpace (A.chart p).source)
    (unit : ∀p y,y∈(A.chart p).target → o.sign p y*o.sign p y=1)
    (sym : ∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (diff : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (ADMpoint : M) :
    ∃ S : ActualC30RMarkedSpinLift A,
      (∀p y,S.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y)) ∧
      Nonempty (ActualGenuineWholeTailSpinFrame S (A.chart ADMpoint)) := by
  have rel := the_same_original_compact_cut_with_its_own_spherical_boundary_has_zero_true_relative_second_singular_homology
    C b hb sep J actualCompact
  obtain ⟨P⟩:=actual_original_complete_physical_atlas_supplies_its_genuine_singular_edge_and_triangle_choices (A:=A) (o:=o) unit sym pos diff
  exact the_original_physical_cut_relative_group_and_true_sphere_frames_give_the_same_whole_smooth_spin_atlas_and_its_literal_uncut_ADM_frame
    P C b hb sep J rel p sameCut connected unit sym pos diff ADMpoint

#print axioms the_original_boundary_spheres_generate_every_real_mod_two_second_singular_class_of_their_own_compact_truncation
#print axioms the_same_genuine_original_compact_cut_and_its_registered_sphere_frames_supply_the_entire_physical_spin_lift_and_its_original_uncut_ADM_frame
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
