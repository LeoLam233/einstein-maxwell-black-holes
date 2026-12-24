import TOD6_OTHER_END_ACTUAL_C30R_THE_REAL_ORDINARY_AND_DOUBLE_FINITE_FACES_OF_THE_SEPARATED_SECTION_RETAIN_THEIR_ENTIRE_BOUNDED_ROOT_DISK_AND_THE_PHYSICAL_READER_IN_BOTH_DIRECTIONS
import TOD6_OTHER_END_ACTUAL_C30R_THE_COMPLETE_SEPARATED_FINITE_EDGE_IN_EACH_ACTUAL_PERSISTENT_PHYSICAL_HALF_ROOM_IS_HOMEOMORPHIC_TO_THE_ORIGINAL_OPEN_ANGULAR_DISK_AND_RETAINS_ITS_INVERSE_AND_MARKED_CENTER_R3
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_FITTED_NATIVE_CUT_OF_THE_ORIGINAL_RADIAL_TRUNCATION_PRODUCES_ONE_COMPACT_MIXED_EDGE_WITH_ALL_ITS_INTRINSIC_MARKS_AND_BOTH_CORNER_AXES_ON_ITS_OWN_SELECTED_SMOOTH_PHYSICAL_SECTION
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4 Topology

/-- The actual finite edge itself is locally a two-dimensional topological
manifold. Both ordinary parts and the corner are included. The copy of each
disk lies inside an arbitrarily prescribed neighbourhood of the *label*,
and its inverse is the retained physical room reader. -/
theorem ClassificationInput.the_whole_real_marked_finite_edge_of_the_same_connected_section_from_the_original_cut_is_locally_an_open_two_disk_in_its_separated_topology_with_its_true_inverse
    [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (H:ClassificationInput (M:=M) (S:=S))(G:Set H.outside)(cl:IsClosed G)(pc:IsPreconnected G)(ne:G.Nonempty)
    (mark:ActualS1CompleteMarkedMixedFiniteEdge H G):
    let Z:=OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    let Ed:Set Z:=closure (actualS1OriginalInteriorLabels H G)∩{l|l.point∉H.outside}
    ∀l:Ed,∀N:Set Z,IsOpen N→l.val∈N→
      ∃(a:ℝ)(y:SpaceModel)(A:ActualS1NativeTerminalFinitePhysicalFace H l.val.point a y)
        (side:Set M)(P:ActualS1FiniteHalfRoom l.val.point {u|A.rho u=0} side)(O:Set Ed),
      RealFiniteHalfRoomReadsWholeDisk P ∧ IsOpen O ∧ l∈O ∧ O⊆Subtype.val ⁻¹' N ∧
      ∃ e:(↥(ball (0:LabelPlane) P.r))≃ₜ↥O,
        (e ⟨0,mem_ball_self P.r_pos⟩).val=l ∧
        (∀v,(e v).val.val.point=P.write (v.val,max (P.a v.val) (P.b v.val))) ∧
        ∀w,(e.symm w).val=(P.read w.val.val.point).1:=by
  classical
  intro Z Ed l N No ln
  obtain ⟨_,_,_,faces⟩:=mark
  obtain ⟨a,y,A,old,U,_,_,sgU,Uo,lp,_,graph,_⟩:=faces l
  let L:=l.val; let K:Set M:={u|A.rho u=0}
  obtain ⟨N₁,V,W,N₁o,Vo,N₁U,VD,pers,lWin,small⟩:=
    H.actualS1_any_true_open_label_window_contains_a_persistent_original_physical_branch L N U No ln Uo lp
  have lV:L.germ=𝓝[V] L.point:=
    (original_actual_persistent_one_branch_detects_same_side_window H.outside N₁ V
      (fun u h=>by obtain ⟨A',k,_⟩:=pers u h;exact ⟨A',Or.inl k.symm⟩) L lWin).2
  have nearV:∀ᶠ u in 𝓝 L.point,(u∈V)=(u∈old):=
    nhdsWithin_eq_iff_eventuallyEqSet.mp (lV.symm.trans sgU)
  let Good:=N₁∩{u|u∈V↔u∈old}
  have good:Good∈𝓝 L.point:=inter_mem (N₁o.mem_nhds lWin.1) (nearV.mono (fun _ h=>Iff.of_eq h))
  have outside:L.point∉H.outside:=l.property.2
  have clDOC:=original_actual_side_germ_base_point_in_exterior_closure H.outside L
  have which:L.point∈H.HplusClosed∨L.point∈H.HminusClosed:=by
    let P₀:=chronoPast H.g H.timeDirection H.saturatedEnd
    let F₀:=chronoFuture H.g H.timeDirection H.saturatedEnd
    have out:H.outside=P₀∩F₀:=rfl
    have pC:L.point∈closure P₀:=closure_mono (show H.outside⊆P₀ by rw [out];exact inter_subset_left) clDOC
    have fC:L.point∈closure F₀:=closure_mono (show H.outside⊆F₀ by rw [out];exact inter_subset_right) clDOC
    by_cases h:L.point∈P₀
    · refine Or.inr ⟨fC,?_⟩
      intro d
      apply outside
      change L.point∈P₀∩F₀
      exact ⟨h,interior_subset d⟩
    · exact Or.inl ⟨pC,fun q=>h (interior_subset q)⟩
  have zero:∀ᶠ u in 𝓝 L.point,A.rho u=0↔u∈K:=Eventually.of_forall (fun _=>Iff.rfl)
  have half:∃(side:Set M)(P:ActualS1FiniteHalfRoom L.point K side),
      P.U⊆Good∧(∀u∈P.U,u∈V↔u∈side)∧RealFiniteHalfRoomReadsWholeDisk P:=by
    have single (s:(L.point∈H.HplusClosed∧L.point∉H.HminusClosed)∨
        (L.point∈H.HminusClosed∧L.point∉H.HplusClosed)):
        ∃(side:Set M)(P:ActualS1FiniteHalfRoom L.point K side),
          P.U⊆Good∧(∀u∈P.U,u∈V↔u∈side)∧RealFiniteHalfRoomReadsWholeDisk P:=by
      have io:=H.other_end_actual_ordinary_label_is_single_exterior_germ L s
      have eqv:∀ᶠ u in 𝓝 L.point,(u∈V)=(u∈H.outside):=
        nhdsWithin_eq_iff_eventuallyEqSet.mp (lV.symm.trans io)
      let need:=Good∩{u|u∈V↔u∈H.outside}
      have need':need∈𝓝 L.point:=inter_mem good (eqv.mono (fun _ h=>Iff.of_eq h))
      obtain ⟨_,P,small',reads⟩:=
        H.actualS1_each_ordinary_finite_label_returns_the_same_smooth_section_with_its_one_true_active_half_room_with_the_entire_bounded_root_and_true_inverse_on_its_own_disk
          L s K A.rho A.rho_smooth A.rho_zero zero A.tangent_positive need need'
      exact ⟨H.outside,P,small'.trans inter_subset_left,fun u h=>(small' h).2,reads⟩
    by_cases double:L.point∈H.HplusClosed∩H.HminusClosed
    · obtain ⟨side,_,_,_,P,sp,same,full⟩:=
        H.actualS1_the_selected_original_double_label_owns_a_full_connected_half_room_of_the_same_smooth_finite_cut_with_the_entire_bounded_root_and_true_inverse_on_its_own_disk
          L double.1 double.2 K A.rho A.rho_smooth A.rho_zero zero A.tangent_positive V lV Good good
      exact ⟨side,P,sp,same,full⟩
    · rcases which with hp|hm
      · exact single (Or.inl ⟨hp,fun hm=>double ⟨hp,hm⟩⟩)
      · exact single (Or.inr ⟨hm,fun hp=>double ⟨hp,hm⟩⟩)
  obtain ⟨side,P,sub,sides,pr⟩:=half
  have known(u:H.outside)(hu:u.val∈P.U∩V):u∈G↔u.val∈K:=
    graph u ⟨N₁U (sub hu.1).1,((sub hu.1).2).mp hu.2⟩
  obtain ⟨t,ht⟩:=ne
  have self:connectedComponentIn G t=G:=
    (connectedComponentIn_subset G t).antisymm (pc.subset_connectedComponentIn ht (Subset.refl G))
  have hit:L∈closure (actualS1OriginalInteriorLabels H (connectedComponentIn G t)):=by
    rw [self];exact l.property.1
  have ds:=H.other_end_actual_the_entire_selected_finite_edge_has_its_original_angular_disk_chart_with_its_marked_center_and_physical_inverse
    G cl t ht L K side V W P pr.1 Vo VD (fun u h=>pers u (sub h).1) lWin.2 sides known hit
  dsimp only at ds
  rw [self] at ds
  let Win:=OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) P.U V
  let O:Set Ed:=Subtype.val ⁻¹' Win
  obtain ⟨op,e,center,points,inverse⟩:=ds
  have eqcenter:(e ⟨0,mem_ball_self P.r_pos⟩).val=l:=Subtype.ext center
  have inN:O⊆Subtype.val ⁻¹' N:=by
    intro x hx
    exact small ⟨(sub hx.1).1,hx.2⟩
  exact ⟨a,y,A,side,P,O,pr,op,eqcenter ▸ (e ⟨0,mem_ball_self P.r_pos⟩).property,inN,
         e,eqcenter,points,inverse⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_whole_real_marked_finite_edge_of_the_same_connected_section_from_the_original_cut_is_locally_an_open_two_disk_in_its_separated_topology_with_its_true_inverse
