import C30RSeatSpin.OriginalPhysicalTheSameFiniteSeparatingNativeTreeGluesAllItsActualDiskRoomsWithoutLosingAnyUnsharedBoundaryR3
import C30RSeatSpin.OriginalPhysicalAnActualDualSeamIsItsOwnClosedMiddleIntervalAndCanTouchOnlyItsTwoRealDisksR3

/-! The global low cut is a disk, not just a union of local topological
disks. On the very same angular carrier its whole boundary is the
global high-low interface: a transverse low dual edge loses only its
open middle and keeps both three-quarter endpoints. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
universe u
variable {X K : Type u} [TopologicalSpace X]
variable {R : ActualOriginalAngularFiniteSimplicialRealization K X}
namespace ActualNativeAngularTreeCotree
variable (D : ActualNativeAngularTreeCotree R)

private def actualAffineMiddleQuarterDiameter :
    actualNativeAngularDiameter ≃ₜ Icc (1/4:ℝ) (3/4) :=
  { toFun := fun s=>⟨(s.val+2)/4,by
      obtain ⟨l,r⟩ := s.property
      exact ⟨by linarith,by linarith⟩⟩
    invFun := fun r=>⟨4*r.val-2,by
      obtain ⟨l,h⟩ := r.property
      exact ⟨by linarith,by linarith⟩⟩
    left_inv := fun s=>Subtype.ext (by change 4*((s.val+2)/4)-2=s.val; ring)
    right_inv := fun s=>Subtype.ext (by change (4*s.val-2+2)/4=s.val; ring)
    continuous_toFun := by
      apply Continuous.subtype_mk
      fun_prop
    continuous_invFun := by
      apply Continuous.subtype_mk
      fun_prop }

private theorem own_native_dual_edge_between_given_two_faces_is_unique
    (e f : R.RealUnorientedEdge) (he : e∈D.dual) (hf : f∈D.dual)
    (h : (D.faceFirst e=D.faceFirst f ∧ D.faceSecond e=D.faceSecond f) ∨
      (D.faceFirst e=D.faceSecond f ∧ D.faceSecond e=D.faceFirst f)) : f=e := by
  classical
  letI : DecidableEq R.RealUnorientedEdge := nativePhysicalEdgeDecidableEq R
  by_contra ne
  have w : originalSelectedNativeWalk D.faceFirst D.faceSecond (D.dual.erase e) (D.faceFirst f) (D.faceSecond f) :=
    Relation.EqvGen.rel _ _ ⟨f,Finset.mem_erase.mpr ⟨ne,hf⟩,rfl,rfl⟩
  apply D.eachDualCut e he
  rcases h with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q]
  · exact w
  · exact Relation.EqvGen.symm _ _ w

private theorem own_native_dual_face_intersection_is_its_middle
    (e : R.RealUnorientedEdge) (he : e∈D.dual) :
    D.actualDualMiddleSeam e=D.nativeTreeCutLowFaceRoom (D.faceFirst e)∩D.nativeTreeCutLowFaceRoom (D.faceSecond e) := by
  ext x
  rw [D.the_same_two_distinct_actual_low_face_disks_meet_exactly_along_their_own_dual_middle_edge _ _ (D.faceDistinct e)]
  constructor
  · rintro ⟨p,q⟩
    exact ⟨e,he,Or.inl ⟨rfl,rfl⟩,p,q.1,q.2⟩
  · rintro ⟨f,hf,j,p,l,r⟩
    have eq := D.own_native_dual_edge_between_given_two_faces_is_unique e f he hf j
    subst f
    exact ⟨p,l,r⟩

private theorem own_native_low_face_edge_coordinate_vanishes
    {x : X} {t : R.NativeClosedTriangle} (e : R.RealUnorientedEdge)
    (et : e.val⊆t.val) (hx : x∈R.nativeBarycentricCell e.val) :
    ∃i∈t.val,nativeCutWeight (R:=R) x i=0 := by
  letI : Finite K := R.labelsFinite
  have e2 : e.val.ncard=2 := by
    obtain ⟨j,k,jk,eq⟩ := e.property.2
    rw [eq,Set.ncard_pair jk]
  have t3 : t.val.ncard=3 := by
    obtain ⟨a,b,c,ab,ac,bc,eq⟩ := t.property.2
    rw [eq,Set.ncard_insert_of_notMem (by
      rintro (h|h)
      · exact ab h
      · exact ac h),Set.ncard_pair bc]
  have ex : ∃i∈t.val,i∉e.val := by
    by_contra! no
    have h := Set.ncard_mono (show t.val⊆e.val from fun _ h=>no _ h)
    omega
  obtain ⟨i,hi,ie⟩ := ex
  exact ⟨i,hi,(nativeCutWeight_data (R:=R) hx).2.2 i ie⟩

private theorem zero_face_label_gives_its_own_actual_original_edge
    {x : X} {t : R.NativeClosedTriangle} (xt : x∈R.nativeBarycentricCell t.val)
    {i : K} (hi : i∈t.val) (null : nativeCutWeight (R:=R) x i=0) :
    ∃e : R.RealUnorientedEdge,x∈R.nativeBarycentricCell e.val := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  have mk (i j k : K) (shape : t.val={i,j,k}) (jk : j≠k)
      (z : nativeCutWeight (R:=R) x i=0) :
      ∃e : R.RealUnorientedEdge,x∈R.nativeBarycentricCell e.val := by
    have sub : ({j,k}:Set K)⊆t.val := by
      rw [shape]
      rintro a (rfl|rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    let e : R.RealUnorientedEdge :=
      ⟨{j,k},R.everyFacePresent _ t.property.1 _ sub,j,k,jk,rfl⟩
    refine ⟨e,?_⟩
    have d := nativeCutWeight_data (R:=R) xt
    apply (Set.ext_iff.mp
      (the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support e.val)
      (R.sameCarrier x).val).2
    refine ⟨d.1,d.2.1,?_⟩
    intro a ha
    by_cases atI : a=i
    · rw [atI]; exact z
    · apply d.2.2
      rw [shape]
      rintro (rfl|rfl|rfl)
      · exact atI rfl
      · exact ha (Or.inl rfl)
      · exact ha (Or.inr rfl)
  obtain ⟨a,b,c,ab,ac,bc,shape⟩ := t.property.2
  rw [shape] at hi
  rcases hi with rfl|rfl|rfl
  · exact mk i b c shape bc null
  · apply mk i a c _ ac null
    rw [shape]
    ext p
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto
  · apply mk i a b _ ab null
    rw [shape]
    ext p
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto

private theorem strict_inside_own_dual_edge_middle_never_is_high
    (e : R.RealUnorientedEdge) (he : e∈D.dual) {x : X}
    (hx : x∈R.nativeBarycentricCell e.val)
    (lo : (1:ℝ)/4<nativeCutWeight (R:=R) x (D.vertexStart e).val)
    (hi : nativeCutWeight (R:=R) x (D.vertexStart e).val<(3:ℝ)/4) :
    x∉D.nativeTreeCutHigh := by
  classical
  letI : Finite K := R.labelsFinite
  let w := nativeCutWeight (R:=R) x
  have total := D.both_actual_vertex_weights_on_the_same_native_closed_edge_add_to_one e hx
  have right : w (D.vertexFinish e).val<(3:ℝ)/4 := by linarith only [total,lo]
  have data := nativeCutWeight_data (R:=R) hx
  have lt (j : K) : w j<(3:ℝ)/4 := by
    by_cases hj : j∈e.val
    · rw [D.vertexExact] at hj
      rcases hj with rfl|rfl
      · exact hi
      · exact right
    · rw [show w j=0 from data.2.2 j hj]
      norm_num
  rintro (⟨j,b⟩|⟨f,fp,large⟩)
  · exact (not_le_of_gt (lt j)) b
  · have sub : ¬ f.val⊆e.val := by
      intro sub
      have equal2 (g : R.RealUnorientedEdge) : g.val.ncard=2 := by
        obtain ⟨a,b,ab,l⟩ := g.property.2
        rw [l,Set.ncard_pair ab]
      have q : f=e := Subtype.ext (Set.eq_of_subset_of_ncard_le sub
        (by rw [equal2 f,equal2 e]))
      subst f
      exact D.physicallyDisjoint e fp he
    have out : (D.vertexStart f).val∉e.val∨(D.vertexFinish f).val∉e.val := by
      by_contra! h
      apply sub
      rw [D.vertexExact]
      rintro z (rfl|rfl)
      · exact h.1
      · exact h.2
    change (3:ℝ)/4≤w (D.vertexStart f).val+w (D.vertexFinish f).val at large
    rcases out with hf|hf
    · rw [show w (D.vertexStart f).val=0 from data.2.2 _ hf,zero_add] at large
      exact (not_le_of_gt (lt _)) large
    · rw [show w (D.vertexFinish f).val=0 from data.2.2 _ hf,add_zero] at large
      exact (not_le_of_gt (lt _)) large

theorem the_entire_original_low_dual_cut_is_a_disk_with_the_true_global_three_quarter_level_as_its_own_whole_rim
    [T2Space X] [Nonempty X] [ChartedSpace OriginalNativeAnglePlane X] :
    ∃ E : ActualAngularClosedDisk≃ₜ D.nativeTreeCutLow,
      actualNativeDiskRimInCarrier E=D.nativeTreeCutHigh∩D.nativeTreeCutLow := by
  classical
  letI : DecidableEq R.RealUnorientedEdge := nativePhysicalEdgeDecidableEq R
  letI : Finite R.NativeClosedTriangle := R.finiteComplex.subset (fun _ h=>h.1)
  letI : Fintype R.NativeClosedTriangle := Fintype.ofFinite R.NativeClosedTriangle
  letI : Nonempty R.NativeClosedTriangle := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    letI : Finite K := R.labelsFinite
    letI : Fintype K := Fintype.ofFinite K
    let U := R.nativeActualSimplexAt x
    let w := nativeCutWeight (R:=R) x
    have d := nativeCutWeight_data (R:=R) U.property.2
    have ex : ∃j : K,0<w j := by
      by_contra! no
      have zz : ∀j,w j=0 := fun j=>le_antisymm (no j) (d.1 j)
      have w1 : (∑j,w j)=1 := d.2.1
      simp [zz] at w1
    obtain ⟨j,hj⟩ := ex
    let v : R.ActiveVertex := ⟨j,R.everyFacePresent _ U.property.1 _
      (singleton_subset_iff.mpr (R.nativePositiveLabel_is_in_every_true_simplex_carrier U.property.2 hj))⟩
    obtain ⟨L,lc,_,start,_,_,_,_⟩ := R.the_same_original_native_vertex_link_is_one_entire_actual_cycle_with_the_parent_coordinates D v
    have one : ({start.val}:Set K)∈R.actualNativeOriginalVertexLinkComplex v := lc ▸ start.property
    have ne : v.val≠start.val := fun h=>one.1 h
    let e : R.RealUnorientedEdge := ⟨{v.val,start.val},one.2,v.val,start.val,ne,rfl⟩
    exact ⟨D.faceFirst e⟩
  let P := D.nativeTreeCutLowFaceRoom
  choose disk diskRim using D.the_same_actual_low_triangle_piece_has_its_own_round_disk_whose_rim_is_exactly_the_cut_level_and_original_face_edges
  choose mark markWeight using D.same_actual_dual_edge_has_its_old_middle_interval_homeomorphism_with_the_exact_physical_start_weight
  let S (e : ↥D.dual) := (actualAffineMiddleQuarterDiameter.trans (mark e.val)).trans
    (Homeomorph.setCongr (D.own_native_dual_face_intersection_is_its_middle e.val e.property))
  have Sread (e : ↥D.dual) (s : actualNativeAngularDiameter) :
      nativeCutWeight (R:=R) (S e s).val (D.vertexStart e.val).val=(s.val+2)/4 :=
    markWeight e.val (actualAffineMiddleQuarterDiameter s)
  have Rim (t : R.NativeClosedTriangle) (x : X) (h : x∈P t) :
      x∈actualNativeDiskRimInCarrier (disk t) ↔
        x∈D.nativeTreeCutHigh ∨ ∃ i∈t.val,nativeCutWeight (R:=R) x i=0 := by
    let z := (disk t).symm ⟨x,h⟩
    have rz : (disk t z).val=x := congrArg Subtype.val ((disk t).apply_symm_apply ⟨x,h⟩)
    simpa only [rz] using (actualOriginalDiskRim_mem_iff (disk t) z).trans (diskRim t z)
  let B : ActualNativeRimmedTreeDiskRooms D.faceFirst D.faceSecond D.dual P disk :=
    { noLoop := fun e _=>D.faceDistinct e
      onlyNeighbors := by
        rintro t u ne ⟨x,hx⟩
        obtain ⟨e,he,h,_,_,_⟩ := (D.the_same_two_distinct_actual_low_face_disks_meet_exactly_along_their_own_dual_middle_edge t u ne x).1 hx
        exact ⟨e,he,h.elim (fun q=>Or.inl ⟨q.1.symm,q.2.symm⟩) (fun q=>Or.inr ⟨q.2.symm,q.1.symm⟩)⟩
      seam := S
      rim := by
        intro e x h
        have hm : x∈D.actualDualMiddleSeam e.val :=
          (D.own_native_dual_face_intersection_is_its_middle e.val e.property).symm ▸ h
        exact ⟨(Rim _ _ h.1).2 (Or.inr (own_native_low_face_edge_coordinate_vanishes e.val
          ((D.faceExact _ _).2 (Or.inl rfl)) hm.1)),
          (Rim _ _ h.2).2 (Or.inr (own_native_low_face_edge_coordinate_vanishes e.val
          ((D.faceExact _ _).2 (Or.inr rfl)) hm.1))⟩
      noTriple := fun t u v tu tv uv x ht hu hv=>D.there_are_no_three_distinct_actual_low_disks_through_any_one_physical_point t u v tu tv uv ht hu hv }
  have openRule (e : ↥D.dual) (x : X) :
      x∈actualNativeOpenRimSeam (S e) ↔ x∈R.nativeBarycentricCell e.val ∧
        (1:ℝ)/4<nativeCutWeight (R:=R) x (D.vertexStart e.val).val ∧
        nativeCutWeight (R:=R) x (D.vertexStart e.val).val<(3:ℝ)/4 := by
    let p : actualNativeAngularDiameter := ⟨-1,le_rfl,by norm_num⟩
    let q : actualNativeAngularDiameter := ⟨1,by norm_num,le_rfl⟩
    have readL : nativeCutWeight (R:=R) (S e p).val (D.vertexStart e.val).val=(1:ℝ)/4 := by
      rw [Sread]; norm_num [p]
    have readR : nativeCutWeight (R:=R) (S e q).val (D.vertexStart e.val).val=(3:ℝ)/4 := by
      rw [Sread]; norm_num [q]
    have same := D.own_native_dual_face_intersection_is_its_middle e.val e.property
    change (x∈P (D.faceFirst e.val)∩P (D.faceSecond e.val) ∧
      x∉({(S e p).val,(S e q).val}:Set X)) ↔ _
    constructor
    · rintro ⟨room,no⟩
      have m : x∈D.actualDualMiddleSeam e.val := same.symm ▸ room
      let t := (S e).symm ⟨x,room⟩
      have eq : (S e t).val=x := congrArg Subtype.val ((S e).apply_symm_apply ⟨x,room⟩)
      have wt := Sread e t
      rw [eq] at wt
      have tL : -1<t.val := by
        refine lt_of_le_of_ne t.property.1 (fun f=>no (Or.inl ?_))
        have tp : t=p := Subtype.ext f.symm
        exact eq.symm.trans (congrArg (fun i=>(S e i).val) tp)
      have tR : t.val<1 := by
        refine lt_of_le_of_ne t.property.2 (fun f=>no (Or.inr ?_))
        have tq : t=q := Subtype.ext f
        exact eq.symm.trans (congrArg (fun i=>(S e i).val) tq)
      exact ⟨m.1,by linarith only [tL,wt],by linarith only [tR,wt]⟩
    · rintro ⟨cell,lo,hi⟩
      refine ⟨same ▸ (show x∈D.actualDualMiddleSeam e.val from ⟨cell,lo.le,hi.le⟩),?_⟩
      rintro (eq|eq)
      · rw [eq,readL] at lo; exact (lt_irrefl _ lo)
      · rw [eq,readR] at hi; exact (lt_irrefl _ hi)
  have all := B.the_entire_same_finite_native_separating_tree_of_rimmed_disk_rooms_is_one_actual_disk_with_only_its_true_open_seams_removed D.trueDualWalk D.eachDualCut
  obtain ⟨E,eRim⟩ := all
  have U : ActualNativeRimmedTreeDiskRooms.treeDiskRoomUnion (P:=P) Finset.univ=D.nativeTreeCutLow := by
    rw [D.the_actual_low_disk_roster_covers_its_entire_three_quarter_low_half]
    simp [ActualNativeRimmedTreeDiskRooms.treeDiskRoomUnion,P]
  refine ⟨E.trans (Homeomorph.setCongr U),?_⟩
  change actualNativeDiskRimInCarrier E=D.nativeTreeCutHigh∩D.nativeTreeCutLow
  rw [eRim]
  ext x
  constructor
  · rintro ⟨hr,none⟩
    obtain ⟨t,ht⟩ := mem_iUnion.mp hr
    obtain ⟨_,ht⟩ := mem_iUnion.mp ht
    have xt : x∈P t := by
      obtain ⟨s,rfl⟩ := ht
      exact (disk t _).property
    refine ⟨?_,xt.2⟩
    rcases (Rim t x xt).1 ht with high|⟨i,hi,iz⟩
    · exact high
    · by_contra bad
      obtain ⟨e,cell⟩ := zero_face_label_gives_its_own_actual_original_edge xt.1 hi iz
      obtain ⟨de,lo,hi⟩ := (D.the_actual_low_cut_on_each_original_edge_is_its_middle_half_exactly_when_that_edge_is_dual e cell).1 xt.2
      have up : nativeCutWeight (R:=R) x (D.vertexStart e).val<(3:ℝ)/4 :=
        lt_of_le_of_ne hi (fun eq=>bad (Or.inl ⟨(D.vertexStart e).val,le_of_eq eq.symm⟩))
      have down : (1:ℝ)/4<nativeCutWeight (R:=R) x (D.vertexStart e).val := by
        refine lt_of_le_of_ne lo (fun eq=>bad (Or.inl ⟨(D.vertexFinish e).val,?_⟩))
        have w := D.both_actual_vertex_weights_on_the_same_native_closed_edge_add_to_one e cell
        linarith only [w,eq]
      let e0 : ↥D.dual := ⟨e,de⟩
      exact none ⟨e0,Finset.mem_univ _,Finset.mem_univ _,(openRule e0 x).2 ⟨cell,down,up⟩⟩
  · rintro ⟨high,low⟩
    have h : x∈⋃t : R.NativeClosedTriangle,P t :=
      D.the_actual_low_disk_roster_covers_its_entire_three_quarter_low_half ▸ low
    obtain ⟨t,xt⟩ := mem_iUnion.mp h
    refine ⟨mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨Finset.mem_univ _,(Rim _ _ xt).2 (Or.inl high)⟩⟩,?_⟩
    rintro ⟨e,_,_,zo⟩
    obtain ⟨cell,lo,hi⟩ := (openRule e x).1 zo
    exact D.strict_inside_own_dual_edge_middle_never_is_high e.val e.property cell lo hi high

end ActualNativeAngularTreeCotree
#print axioms ActualNativeAngularTreeCotree.the_entire_original_low_dual_cut_is_a_disk_with_the_true_global_three_quarter_level_as_its_own_whole_rim
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
