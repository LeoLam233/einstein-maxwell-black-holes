import C30RSeatSpin.OriginalPhysicalTheBareR20RosterPaysTheBoundaryHomologyOnItsVerySameCountedCompactCutR2
import C30RSeatEndsEveryGenuineMixedComponentCarriesItsJointlySmoothTrueStationaryAngleActionAndTheVerySameNativeAreaReadersUsedInTheR20BranchIntegral
import C30RSeatSpin.OriginalPhysicalTheSameWholePrimalAndDualRimsIdentifyTheOriginalAngularCarrierAsItsOwnTopologicalSphereR3
import C30RSeatSpin.OriginalPhysicalEveryActualSimplicialEdgeOfTheSameAngularFanHasExactlyTwoTrueIncidentTrianglesR3

/-! Obtain the actual topological sphere marking from each native angular chart and its mod-two fillings on the
same actual R20 whose zero-time references and compact cut were
already produced. None of the angular manifolds is replaced. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Topology Tod4 C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

universe u v
variable {M : Type u} {S : Type v} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem the_same_actual_original_compact_smooth_angle_with_mod_two_fillings_is_a_topological_sphere
    {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [PathConnectedSpace Y]
    [ChartedSpace OriginalNativeAnglePlane Y] [IsManifold 𝓘(ℝ,OriginalNativeAnglePlane) ∞ Y]
    (filled : ∀ z : NativeChain Y 1,nativeDel1 Y z=0→∃ v : NativeChain Y 2,nativeDel2 Y v=z) :
    Nonempty (Y≃ₜ actualTopologicalAngularStandardSphere) := by
  classical
  letI : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace OriginalNativeAnglePlane Y
  obtain ⟨I,R,sides⟩ :=
    the_same_compact_original_angular_carrier_has_one_actual_finite_triangulation_with_two_distinct_triangles_at_every_edge (Y:=Y)
  have two (e : R.RealUnorientedEdge) :
      ∃ a b : R.NativeClosedTriangle,a≠b∧∀ t : R.NativeClosedTriangle,e.val⊆t.val↔t=a∨t=b := by
    obtain ⟨p,q,ne,read⟩ := e.property.2
    obtain ⟨A,B,diff,goodA,goodB,full⟩ := sides p q ne (read ▸ e.property.1)
    let a : R.NativeClosedTriangle := ⟨A,goodA⟩
    let b : R.NativeClosedTriangle := ⟨B,goodB⟩
    refine ⟨a,b,fun h=>diff (congrArg Subtype.val h),?_⟩
    intro t
    rw [read,full t.val t.property]
    constructor
    · exact fun h=>h.elim (fun e=>Or.inl (Subtype.ext e)) (fun e=>Or.inr (Subtype.ext e))
    · exact fun h=>h.elim (fun e=>Or.inl (congrArg Subtype.val e)) (fun e=>Or.inr (congrArg Subtype.val e))
  obtain ⟨T⟩ := R.the_same_actual_closed_angle_retains_its_native_complementary_primal_and_dual_trees_with_all_physical_incidence filled two
  exact T.the_same_original_native_tree_cotree_makes_the_whole_actual_angular_carrier_a_topological_sphere


def ActualR20NativeEndAngularTopologicalSphere {H : ClassificationInput (M:=M) (S:=S)}
    (R : OriginalC30RSignedDegreeSection H) : Prop :=
  ∀ i : edgeComponents R.sectionSet, Nonempty (↥i.val ≃ₜ actualTopologicalAngularStandardSphere)

theorem each_actual_original_R20_angle_is_its_own_topological_sphere_from_its_own_smooth_atlas_and_original_mod_two_fillings
    {H : ClassificationInput (M:=M) (S:=S)}
    (R : OriginalC30RSignedDegreeSection H)
    (fill : ∀ (i : edgeComponents R.sectionSet) (_base : ↥i.val) (z : NativeChain ↥i.val 1),
      nativeDel1 ↥i.val z=0→∃ w : NativeChain ↥i.val 2,nativeDel2 ↥i.val w=z) :
    ActualR20NativeEndAngularTopologicalSphere R := by
  classical
  intro i
  let Y := ↥i.val
  obtain ⟨x,hx⟩ := i.property
  have form : connectedComponent x=i.val := hx
  let sample : Y := ⟨x,form ▸ mem_connectedComponent⟩
  have geom :=
    (H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
      R.sectionSet R.mixed).2.1 x
  have hc : IsCompact i.val := form ▸ geom.2.1
  have connected : IsConnected i.val := form ▸ isConnected_connectedComponent
  obtain ⟨P,k,U,b,uopen,du,dynamics,charts⟩ :=
    each_component_of_the_real_mixed_edge_of_R20_has_the_same_smooth_stationary_action_native_metric_charts_in_both_directions_and_signed_recut_density
      R x
  obtain ⟨ch,B,μ,θ,smooth,_⟩ := charts i
  letI : ChartedSpace OriginalNativeAnglePlane Y := ch
  letI : IsManifold 𝓘(ℝ,OriginalNativeAnglePlane) ∞ Y := smooth
  letI : CompactSpace Y := isCompact_iff_compactSpace.mp hc
  letI : ConnectedSpace Y := isConnected_iff_connectedSpace.mp connected
  letI : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace OriginalNativeAnglePlane Y
  letI : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  letI : T2Space (ActualS1OriginalLabel H) := H.original_exterior_actual_separated_completion_is_Hausdorff
  letI : T2Space (edgeOf R.sectionSet) := inferInstanceAs (T2Space (edgeOf R.sectionSet))
  letI : T2Space Y := inferInstanceAs (T2Space ↥i.val)
  exact the_same_actual_original_compact_smooth_angle_with_mod_two_fillings_is_a_topological_sphere
    (Y:=Y) (fill i sample)

theorem the_bare_original_spacetime_gives_a_topological_sphere_on_every_actual_angle_of_its_same_counted_homological_R20_compact_cut
    (H : ClassificationInput (M:=M) (S:=S))
    (core : H.OriginalMarkedCofinalCore) (z₀ : H.FarLabel) :
    let Q := OrbitSpace H.flow H.outside
    ∃ R : OriginalC30RSignedDegreeSection H,
      let I := edgeComponents R.sectionSet
      let Y (i:I) := ↥i.val
      ∃ (D : ∀i:I,PhysicalReferenceForOneOriginalMark R i)
        (outer : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
        (inner : ∀i:I,OpenPartialHomeomorph Q (ℝ×Y i))
        (r d : ℝ) (t : I→ℝ),
      R.R<r ∧ outer.source=H.actualTailQuotient '' {u:H.FarLabel|r<‖u.val‖} ∧
      (∀ i, (inner i).target=Ioi (-Real.log (t i)) ×ˢ (univ : Set (Y i)) ∧
        ∀ s>-Real.log (t i),∀y:Y i,∃ z : ↥(Ioo (0:ℝ) (D i).a),
          z.val=Real.exp (-s) ∧ (inner i).symm (s,y)=(D i).b (z,y)) ∧
      ActualR20OwnCountedEndBoundaryHomology R outer inner d t ∧
      ActualR20NativeEndAngularTopologicalSphere R := by
  obtain ⟨R,D,outer,inner,r,d,t,rr,phys,log,homo⟩ :=
    the_actual_original_R20_roster_already_has_its_own_relative_second_and_angular_first_homology_before_either_maximal_section
      H core z₀
  obtain ⟨C,J,covered,cut,book⟩ := homo
  refine ⟨R,D,outer,inner,r,d,t,rr,phys,log,⟨C,J,covered,cut,book⟩,?_⟩
  exact each_actual_original_R20_angle_is_its_own_topological_sphere_from_its_own_smooth_atlas_and_original_mod_two_fillings
    R book.2.2.1

#print axioms the_same_actual_original_compact_smooth_angle_with_mod_two_fillings_is_a_topological_sphere
#print axioms each_actual_original_R20_angle_is_its_own_topological_sphere_from_its_own_smooth_atlas_and_original_mod_two_fillings
#print axioms the_bare_original_spacetime_gives_a_topological_sphere_on_every_actual_angle_of_its_same_counted_homological_R20_compact_cut
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
