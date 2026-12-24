import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ORIGINAL_LABEL_ON_THE_WHOLE_FINITE_EDGE_OF_THE_DISTINGUISHED_SECTION_HAS_A_CENTERED_OPEN_ANGULAR_DISK_IN_ITS_ACTUAL_SEPARATED_TOPOLOGY_AND_ITS_OWN_PHYSICAL_INVERSE
import C30RSeatEndsBoundaryTrace
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
namespace C30RSeatEnds
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

def edgeOf {H:ClassificationInput (M:=M) (S:=S)} (G:Set H.outside) :
    Set (ActualS1OriginalLabel H) :=
  closure (actualS1OriginalInteriorLabels H G) ∩ {l | l.point ∉ H.outside}

def projectionRoom {H:ClassificationInput (M:=M) (S:=S)} (G:Set H.outside)
    (W:Set (ActualS1OriginalLabel H)) : Set (OrbitSpace H.flow H.outside) :=
  H.actualOrbitProjection '' {u:H.outside | u∈G ∧ ∃ l∈W,l.point=u.val}

/-- A basis of genuine label rooms at each finite face has connected physical
interior projection. The ordinary single sheet and the genuine double corner
use the same original local graph, before any auxiliary reference collar. -/
theorem connected_projected_rooms_on_the_true_edge
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (l:edgeOf R.sectionSet) (N:Set (ActualS1OriginalLabel H)) (No:IsOpen N) (ln:l.val∈N):
    ∃ W:Set (ActualS1OriginalLabel H), IsOpen W ∧ l.val∈W ∧ W⊆N ∧
      IsPreconnected (projectionRoom R.sectionSet W) := by
  classical
  let G := R.sectionSet
  have mark := R.mixed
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

  let Win:=OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) P.U V
  have winO : IsOpen Win := OriginalExteriorSideGerm.isOpen_side_window P.U V P.open_U Vo
  have winL : l.val∈Win := ⟨P.center,lWin.2⟩
  have inner : Win ⊆ N := fun x hx => small ⟨(sub hx.1).1,hx.2⟩
  let C : Set M := (P.U∩K)∩side
  have toD (q:C) : q.val∈H.outside := VD ((sides q.val q.property.1.1).mpr q.property.2)
  let inject : C → H.outside := fun q => ⟨q.val,toD q⟩
  have ci : Continuous inject := continuous_subtype_val.subtype_mk _
  let π : H.outside → OrbitSpace H.flow H.outside := H.actualOrbitProjection
  have im : projectionRoom G Win = range (π ∘ inject) := by
    ext q
    constructor
    · rintro ⟨u,⟨ug,⟨a,aw,ap⟩⟩,eq⟩
      have pU : u.val∈P.U := ap ▸ aw.1
      have bD : a.point∈H.outside := ap.symm ▸ u.property
      have pv : a.point ∈ V := by
        have vmem : V ∈ a.germ := aw.2
        rw [original_exterior_interior_all_label_filters_are_actual_nhds H.outside a bD] at vmem
        exact mem_of_mem_nhds vmem
      have uV : u.val∈V := ap ▸ pv
      have uK : u.val∈K := (known u ⟨pU,uV⟩).mp ug
      let z : C := ⟨u.val,⟨pU,uK⟩,(sides u.val pU).mp uV⟩
      exact ⟨z,eq⟩
    · rintro ⟨z,rfl⟩
      let u := inject z
      have up : u.val∈P.U := z.property.1.1
      have uv : u.val∈V := (sides u.val up).mpr z.property.2
      have ug : u∈G := (known u ⟨up,uv⟩).mpr z.property.1.2
      let b := fun (x:M) (hx:x∈H.outside) =>
        Classical.choice (H.original_exterior_actual_local_branch_pair_at_all_closure (subset_closure hx))
      let a := originalActualExteriorCanonicalInterior H.outside b u
      exact ⟨u,⟨ug,⟨a,⟨up,Vo.mem_nhds uv⟩,rfl⟩⟩,rfl⟩
  let _ : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp P.connected_open
  refine ⟨Win,winO,winL,inner,?_⟩
  rw [show R.sectionSet=G from rfl,im]
  exact isPreconnected_range (H.actualOutsideOrbitOpenProjection.continuous.comp ci)
end
end C30RSeatEnds
end EMClassification
#print axioms EMClassification.C30RSeatEnds.connected_projected_rooms_on_the_true_edge
