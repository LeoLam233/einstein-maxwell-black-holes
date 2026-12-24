import TOD4_TOD5_S1_ACTUAL_ORIGINAL_LABELLED_WEAK_SUPPORT_IS_CLOSED_COMPACT_AND_READS_THE_OLD_CUT_R2
import TOD4_TOD5_S1_ACTUAL_THE_SAME_FINITE_ZERO_SHEET_HAS_ONE_CONNECTED_PHYSICAL_ROOM_ABOVE_ITS_ORIGINAL_SIGNED_ROOTS_R3
import TOD4_TOD5_S1_ACTUAL_DISTINGUISHED_NEW_CUT_COMPONENT_KEEPS_EVERY_WHOLE_CONNECTED_ORIGINAL_GRAPH_GERM_AT_ITS_FINITE_EDGE_R3
import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_WINDOW_EXACT_PROJECTION_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_CANONICAL_INTERIOR_HOMEOMORPH
import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_ALL_CLOSURE_BRANCH_PAIR_R9

namespace EMClassification
open Set Function Filter Topology Tod4
open scoped Topology Manifold ContDiff
noncomputable section

private theorem actualS1_closure_of_a_supported_set_in_the_same_subtype
    {X : Type*} [TopologicalSpace X] (D A : Set X) (DA : D⊆A) (x : A) :
    x.val∈closure D ↔ x∈closure ((Subtype.val : A→X) ⁻¹' D) := by
  constructor
  · intro H
    refine mem_closure_iff_nhds.mpr ?_
    intro U UN
    rw [nhds_subtype_eq_comap] at UN
    obtain ⟨W,WN,cover⟩ := mem_comap.mp UN
    obtain ⟨z,Z,M⟩ := mem_closure_iff_nhds.mp H W WN
    exact ⟨⟨z,DA M⟩,cover Z,M⟩
  · intro H
    exact closure_mono (image_preimage_subset _ _)
      (image_closure_subset_closure_image continuous_subtype_val ⟨x,H,rfl⟩)

private theorem actualS1_an_open_label_window_keeps_exactly_its_own_closure_germ
    {X : Type*} [TopologicalSpace X] (A W : Set X) (Wo : IsOpen W) (x : W) :
    x.val∈closure A ↔ x.val∈closure (W∩A) := by
  apply Iff.intro ?_ (fun H=>closure_mono (show W∩A⊆A from inter_subset_right) H)
  intro C
  refine mem_closure_iff_nhds.mpr ?_
  intro U UN
  obtain ⟨z,Z,L⟩ := mem_closure_iff_nhds.mp C (U∩W) (inter_mem UN (Wo.mem_nhds x.property))
  exact ⟨z,Z.1,Z.2,L⟩

private theorem actualS1_homeomorph_reads_both_closures_in_their_true_subtypes
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X≃ₜ Y) (A : Set X) (y : Y) :
    e.symm y∈closure A ↔ y∈closure (e '' A) := by
  constructor
  · intro H
    exact image_closure_subset_closure_image e.continuous ⟨e.symm y,H,e.apply_symm_apply y⟩
  · intro H
    have M : e.symm y∈closure (e.symm '' (e '' A)) :=
      image_closure_subset_closure_image e.symm.continuous ⟨y,H,rfl⟩
    rwa [←image_comp,show e.symm ∘ e=id from funext e.symm_apply_apply,image_id] at M

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 30000000 in
/-- The actual local half-room of the physical finite section fits
entirely into the original distinguished acausal component. The
whole separated finite edge in that room is the continuous image
of the one physical maximum graph, with its genuinely selected
side retained across the corner. No point of an opposite label
can be used for the component or for the finite edge. -/
theorem ClassificationInput.actualS1_the_same_local_half_room_is_the_distinguished_component_and_gives_one_connected_open_room_of_its_separated_finite_edge
    (H : ClassificationInput (M:=M) (S:=S))
    (G : Set H.outside) (Gc : IsClosed G) (t : H.outside) (tG : t∈G)
    (l : ActualS1OriginalLabel H) (K side V W : Set M)
    (P : ActualS1FiniteHalfRoom l.point K side)
    (Vo : IsOpen V) (VE : V⊆H.outside)
    (pers : ∀ u∈P.U,∃ A : OriginalLocalExteriorBranchPair H.outside u,A.pos=V∧A.neg=W)
    (sg : V∈l.germ)
    (same : ∀ u∈P.U,u∈V↔u∈side)
    (graph : ∀ u : H.outside,u.val∈P.U∩V→(u∈G↔u.val∈K))
    (hit : l∈closure (actualS1OriginalInteriorLabels H (connectedComponentIn G t))) :
    let S₁ := connectedComponentIn G t
    let Win := OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) P.U V
    let Edge := closure (actualS1OriginalInteriorLabels H S₁)∩{w | w.point∉H.outside}
    IsOpen Win ∧ l∈Win ∧ IsPreconnected (Win∩Edge) ∧
      (∀ u : H.outside,u.val∈P.U∩V→(u∈S₁↔u.val∈K)) ∧
      OriginalExteriorSideGerm.point '' (Win∩Edge)=(P.U∩closure (K∩side))\side := by
  classical
  intro S₁ Win Edge
  let B (q : M) (Q : q∈H.outside) : OriginalLocalExteriorBranchPair H.outside q :=
    Classical.choice (H.original_exterior_actual_local_branch_pair_at_all_closure (subset_closure Q))
  let i := originalActualExteriorCanonicalInterior H.outside B
  have iC : Continuous i := original_actual_canonical_interior_continuous H.outside B
  have iP (q : H.outside) : (i q).point=q.val := rfl
  have iF (q : H.outside) : (i q).germ=𝓝 q.val := rfl
  have eqI (C : Set H.outside) : actualS1OriginalInteriorLabels H C=i '' C := by
    refine subset_antisymm ?_ ?_
    · rintro x ⟨q,Q,qp⟩
      have xO : x.point∈H.outside := qp ▸ q.property
      have gp : (i q).point=x.point := qp
      refine ⟨q,Q,original_exterior_side_germs_eq_on_point_and_filter (i q) x gp ?_⟩
      rw [iF,original_exterior_interior_all_label_filters_are_actual_nhds H.outside x xO,qp]
    · rintro _ ⟨q,Q,rfl⟩
      exact ⟨q,Q,rfl⟩
  have WinO : IsOpen Win := OriginalExteriorSideGerm.isOpen_side_window P.U V P.open_U Vo
  have lW : l∈Win := ⟨P.center,sg⟩
  have readI (u : H.outside) : i u∈Win ↔ u.val∈P.U∩V := by
    change ((i u).point∈P.U ∧ V∈(i u).germ) ↔ u.val∈P.U∧u.val∈V
    rw [iP,iF]
    exact and_congr_right (fun _=>⟨mem_of_mem_nhds,Vo.mem_nhds⟩)
  let OpenCut := (P.U∩K)∩V
  have ec : OpenCut=(P.U∩K)∩side := by
    ext x
    exact ⟨fun X=>⟨X.1,(same x X.1.1).mp X.2⟩,fun X=>⟨X.1,(same x X.1.1).mpr X.2⟩⟩
  have openConnected : IsPreconnected OpenCut := ec.symm ▸ P.connected_open
  have OpenCutE : OpenCut⊆H.outside := fun _ U=>VE U.2
  let j (u : OpenCut) : H.outside := ⟨u.val,OpenCutE u.property⟩
  have jC : Continuous j := continuous_subtype_val.subtype_mk _
  have equivRange : range j=G∩i ⁻¹' Win := by
    ext u
    constructor
    · rintro ⟨q,rfl⟩
      have Q : (j q).val∈P.U∩V := ⟨q.property.1.1,q.property.2⟩
      exact ⟨(graph _ Q).mpr q.property.1.2,(readI _).mpr Q⟩
    · intro Q
      have Vq := (readI u).mp Q.2
      let w : OpenCut := ⟨u.val,⟨⟨Vq.1,(graph u Vq).mp Q.1⟩,Vq.2⟩⟩
      exact ⟨w,Subtype.ext rfl⟩
  let _ : PreconnectedSpace OpenCut := isPreconnected_iff_preconnectedSpace.mp openConnected
  have PC : IsPreconnected (G∩i ⁻¹' Win) := equivRange ▸ isPreconnected_range jC
  obtain ⟨_,keep,_,sameCl⟩ :=
    actualS1_distinguished_connected_component_keeps_whole_local_graph_and_its_same_separated_closure_germ
      i G t tG Gc l Win WinO lW ((eqI S₁) ▸ hit) PC
  have graph' (u : H.outside) (U : u.val∈P.U∩V) : u∈S₁↔u.val∈K :=
    ⟨fun X=>(graph u U).mp (connectedComponentIn_subset G t X),
      fun X=>keep ⟨(graph u U).mpr X,(readI u).mpr U⟩⟩
  obtain ⟨A,pointA⟩ := original_actual_persistent_branch_label_lifts_closed_window_reads_point H.outside P.U V W pers
  let ClosedSide := closure V∩P.U
  let Q : Set ClosedSide := Subtype.val ⁻¹' OpenCut
  have OpenCutCl : OpenCut⊆ClosedSide := fun _ U=>⟨subset_closure U.2,U.1.1⟩
  have readPoint (u : ClosedSide) : (A u).val.point=u.val := by
    have X := pointA (A u)
    rw [A.symm_apply_apply] at X
    exact X.symm
  have EQ : (Subtype.val : Win→ActualS1OriginalLabel H) ⁻¹' (Win∩i '' G)=A '' Q := by
    ext u
    constructor
    · rintro ⟨U,⟨q,Qg,qi⟩⟩
      have qb : i q∈Win := qi.symm ▸ U
      have Vq := (readI q).mp qb
      have kQ : (A.symm u).val∈OpenCut := by
        rw [pointA u,←qi,iP]
        exact ⟨⟨Vq.1,(graph q Vq).mp Qg⟩,Vq.2⟩
      exact ⟨A.symm u,kQ,A.apply_symm_apply u⟩
    · rintro ⟨w,Wq,rfl⟩
      change w.val∈OpenCut at Wq
      let q : H.outside := ⟨w.val,OpenCutE Wq⟩
      have uV : q.val∈P.U∩V := ⟨Wq.1.1,Wq.2⟩
      have sameL := original_exterior_side_germs_eq_on_point_and_filter
        (i q) (A w).val (readPoint w).symm
      have sameF : (i q).germ=(A w).val.germ := by
        rw [iF,original_exterior_interior_all_label_filters_are_actual_nhds
          H.outside (A w).val ((readPoint w).symm ▸ q.property),readPoint]
      exact ⟨(A w).property,⟨q,(graph q uV).mpr Wq.1.2,sameL sameF⟩⟩
  have readsClosed (u : Win) :
      u.val∈closure (i '' G) ↔ u.val.point∈closure (K∩V) := by
    calc
      u.val∈closure (i '' G) ↔ u.val∈closure (Win∩i '' G) :=
        actualS1_an_open_label_window_keeps_exactly_its_own_closure_germ _ _ WinO u
      _ ↔ u∈closure (A '' Q) := by
        rw [←EQ]
        exact actualS1_closure_of_a_supported_set_in_the_same_subtype _ _ inter_subset_left u
      _ ↔ A.symm u∈closure Q :=
        (actualS1_homeomorph_reads_both_closures_in_their_true_subtypes A Q u).symm
      _ ↔ (A.symm u).val∈closure OpenCut :=
        (actualS1_closure_of_a_supported_set_in_the_same_subtype _ _ OpenCutCl (A.symm u)).symm
      _ ↔ u.val.point∈closure (K∩V) := by
        have U := (A.symm u).property.2
        rw [←pointA u]
        have pe := actualS1_an_open_label_window_keeps_exactly_its_own_closure_germ
          (K∩V) P.U P.open_U (⟨(A.symm u).val,U⟩ : P.U)
        have assoc : OpenCut=P.U∩(K∩V) := Set.inter_assoc _ _ _
        exact assoc.symm ▸ pe.symm
  have physicalClose (u : M) (U : u∈P.U) :
      u∈closure (K∩V)↔u∈closure (K∩side) := by
    have e := actualS1_an_open_label_window_keeps_exactly_its_own_closure_germ
      (K∩V) P.U P.open_U (⟨u,U⟩ : P.U)
    have f := actualS1_an_open_label_window_keeps_exactly_its_own_closure_germ
      (K∩side) P.U P.open_U (⟨u,U⟩ : P.U)
    have Q : P.U∩(K∩V)=P.U∩(K∩side) := by
      rw [←Set.inter_assoc,←Set.inter_assoc]
      exact ec
    rw [Q] at e
    exact e.trans f.symm
  have inside (u : ClosedSide) : u.val∈H.outside↔u.val∈V := by
    obtain ⟨R,Rp,_⟩ := pers u.val u.property.2
    refine ⟨?_,fun h=>VE h⟩
    intro I
    rcases R.cover ⟨I,mem_of_mem_nhds R.window_nhds⟩ with h|h
    · exact Rp ▸ h
    · have pC : u.val∈closure R.pos := Rp.symm ▸ u.property.1
      obtain ⟨x,X,Y⟩ := mem_closure_iff_nhds.mp pC R.neg (R.neg_open.mem_nhds h)
      exact (Set.disjoint_left.mp R.disjoint_sides Y X).elim
  let Ephys := (P.U∩closure (K∩side))\side
  have EphysCl : Ephys⊆ClosedSide := fun x X=>⟨closure_mono inter_subset_right
    ((physicalClose x X.1.1).mpr X.1.2),X.1.1⟩
  have transport (u : Win) : u.val∈Edge↔(A.symm u).val∈Ephys := by
    let q := A.symm u
    have S : q.val=u.val.point := pointA u
    have E : u.val∈closure (i '' S₁)↔u.val∈closure (i '' G) := by
      constructor
      · intro U
        have X : u.val∈Win∩closure (i '' S₁) := ⟨u.property,U⟩
        exact (sameCl ▸ X).2
      · intro U
        have X : u.val∈Win∩closure (i '' G) := ⟨u.property,U⟩
        exact (sameCl.symm ▸ X).2
    have eq : (q.val∈closure (K∩side)) ↔ u.val∈closure (i '' S₁) := by
      refine (physicalClose q.val q.property.2).symm.trans ?_
      rw [S]
      exact (readsClosed u).symm.trans E.symm
    have Q : q.val∈side↔u.val.point∈H.outside := by
      rw [←S]
      exact (same q.val q.property.2).symm.trans (inside q).symm
    have neg : q.val∉side↔u.val.point∉H.outside := not_congr Q
    change (u.val∈closure (actualS1OriginalInteriorLabels H S₁)∧u.val.point∉H.outside) ↔
      (q.val∈P.U ∧ q.val∈closure (K∩side))∧q.val∉side
    rw [eqI S₁]
    exact ⟨fun X=>⟨⟨q.property.2,eq.mpr X.1⟩,neg.mpr X.2⟩,fun X=>⟨eq.mp X.1.2,neg.mp X.2⟩⟩
  let lift (q : Ephys) : ActualS1OriginalLabel H := (A ⟨q.val,EphysCl q.property⟩).val
  have liftC : Continuous lift := continuous_subtype_val.comp
    (A.continuous.comp (continuous_subtype_val.subtype_mk _))
  have rangeLift : range lift=Win∩Edge := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨q,rfl⟩
      let u := A (⟨q.val,EphysCl q.property⟩ : ClosedSide)
      have D : (A.symm u).val∈Ephys := by rw [show A.symm u=(⟨q.val,EphysCl q.property⟩ : ClosedSide) from A.symm_apply_apply _];exact q.property
      exact ⟨u.property,(transport u).mpr D⟩
    · rintro w ⟨U,E⟩
      let u : Win := ⟨w,U⟩
      let q : Ephys := ⟨(A.symm u).val,(transport u).mp E⟩
      have same : (⟨q.val,EphysCl q.property⟩ : ClosedSide)=A.symm u := Subtype.ext rfl
      exact ⟨q,(congrArg (fun z : ClosedSide=>(A z).val) same).trans (congrArg Subtype.val (A.apply_symm_apply u))⟩
  have points : OriginalExteriorSideGerm.point '' (Win∩Edge)=Ephys := by
    rw [←rangeLift]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨u,⟨q,rfl⟩,rfl⟩
      exact (readPoint ⟨q.val,EphysCl q.property⟩).symm ▸ q.property
    · intro q Q
      let r : Ephys := ⟨q,Q⟩
      exact ⟨lift r,mem_range_self r,readPoint ⟨q,EphysCl Q⟩⟩
  have Cedge : IsPreconnected Ephys := P.connected_edge
  let _ : PreconnectedSpace Ephys := isPreconnected_iff_preconnectedSpace.mp Cedge
  exact ⟨WinO,lW,rangeLift ▸ isPreconnected_range liftC,graph',points⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_the_same_local_half_room_is_the_distinguished_component_and_gives_one_connected_open_room_of_its_separated_finite_edge
