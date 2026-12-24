import C30RSeatSpin.OriginalPhysicalTheActualDualTreeLowHalfIsOneClosedDiskWithExactlyTheSameGlobalThreeQuarterRimR3
import C30RSeatSpin.OriginalPhysicalEveryHighVertexRoomIsItsOwnClosedDiskWithExactlyTheNativeCutAndMaximalTieRimR2
import C30RSeatSpin.OriginalPhysicalEachPrimalHighSeamIsItsOwnTwoActualTriangleSpokesWithOnlyItsTrueCutEndpointsRemainingR3

/-! The primal vertex rooms glue along an actual tree, just like the
dual triangle rooms. The two assembled disks have the same entire
native cut as boundary. The original point space, with its original
finite geometric realization, is then the union of these two disks
along that full rim. -/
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

private theorem three_distinct_actual_primal_vertex_rooms_cannot_meet
    (a b c : R.ActiveVertex) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (x : X) (ha : x∈D.nativeTreeCutHighVertexRoom a)
    (hb : x∈D.nativeTreeCutHighVertexRoom b) (hc : x∈D.nativeTreeCutHighVertexRoom c) : False := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  let w := nativeCutWeight (R:=R) x
  obtain ⟨_,_,_,tie,low⟩ :=
    (D.the_actual_closed_primal_edge_intersections_are_exactly_the_two_maximal_weight_rooms_at_their_common_middle_spoke a b ab x).1 ⟨ha,hb⟩
  have same : w a.val=w c.val := le_antisymm (hc.2 _) (ha.2 _)
  have distinct (u v : R.ActiveVertex) (uv : u≠v) : u.val≠v.val := fun h=>uv (Subtype.ext h)
  have split : (∑j∈({a.val,b.val,c.val}:Finset K),w j)≤∑j,w j := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _=>(nativeCutWeight_data (R:=R) (R.nativeActualSimplexAt x).property.2).1 j)
  have total : (∑j,w j)=1 := (nativeCutWeight_data (R:=R) (R.nativeActualSimplexAt x).property.2).2.1
  rw [total,Finset.sum_insert (by simp [distinct a b ab,distinct a c ac]),
    Finset.sum_insert (by simp [distinct b c bc]),Finset.sum_singleton] at split
  linarith only [split,tie,low,same]

theorem the_entire_original_high_primal_cut_is_a_disk_whose_whole_rim_is_the_same_original_three_quarter_interface
    [T2Space X] [Nonempty X] [ChartedSpace OriginalNativeAnglePlane X] :
    ∃ E : ActualAngularClosedDisk≃ₜ D.nativeTreeCutHigh,
      actualNativeDiskRimInCarrier E=D.nativeTreeCutHigh∩D.nativeTreeCutLow := by
  classical
  letI : DecidableEq R.RealUnorientedEdge := nativePhysicalEdgeDecidableEq R
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  letI : Fintype R.ActiveVertex := Fintype.ofFinite _
  have active (x : X) (j : K) (pos : 0<nativeCutWeight (R:=R) x j) : ({j}:Set K)∈R.complex :=
    R.everyFacePresent _ (R.nativeActualSimplexAt x).property.1 _
      (singleton_subset_iff.mpr (R.nativePositiveLabel_is_in_every_true_simplex_carrier
        (R.nativeActualSimplexAt x).property.2 pos))
  letI : Nonempty R.ActiveVertex := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    let w := nativeCutWeight (R:=R) x
    have d := nativeCutWeight_data (R:=R) (R.nativeActualSimplexAt x).property.2
    have ex : ∃j : K,0<w j := by
      by_contra! no
      have zero (j : K) : w j=0 := le_antisymm (no j) (d.1 j)
      have h : (∑ j,w j)=1 := d.2.1
      simp [zero] at h
    obtain ⟨j,h⟩ := ex
    exact ⟨⟨j,active x j h⟩⟩
  let P := D.nativeTreeCutHighVertexRoom
  choose disk diskRead using D.each_actual_high_primal_vertex_sector_is_one_native_disk_keeping_its_own_vertex_cut_and_all_whole_maximum_tie_edges
  choose seam seamRead using (fun e : ↥D.primal=>
    D.the_two_actual_high_vertex_rooms_on_each_primal_edge_share_the_true_closed_interval_of_its_two_native_spokes e.val e.property)
  have rim (i : R.ActiveVertex) (x : X) (h : x∈P i) :
      x∈actualNativeDiskRimInCarrier (disk i) ↔ x∈D.nativeTreeCutLow ∨
        ∃j≠i.val,nativeCutWeight (R:=R) x j=nativeCutWeight (R:=R) x i.val := by
    let y := (disk i).symm ⟨x,h⟩
    have yd : (disk i y).val=x := congrArg Subtype.val ((disk i).apply_symm_apply ⟨x,h⟩)
    simpa only [yd] using (actualOriginalDiskRim_mem_iff (disk i) y).trans (diskRead i y)
  let B : ActualNativeRimmedTreeDiskRooms D.vertexStart D.vertexFinish D.primal P disk :=
    { noLoop := fun e _=>D.vertexDistinct e
      onlyNeighbors := by
        rintro i j ne ⟨x,hx⟩
        obtain ⟨e,ep,shape,_,_⟩ :=
          (D.the_actual_closed_primal_edge_intersections_are_exactly_the_two_maximal_weight_rooms_at_their_common_middle_spoke i j ne x).1 hx
        have eq := (D.vertexExact e).symm.trans shape
        have a : (D.vertexStart e).val∈({i.val,j.val}:Set K) := eq ▸ (Or.inl rfl)
        have b : (D.vertexFinish e).val∈({i.val,j.val}:Set K) := eq ▸ (Or.inr rfl)
        have dv := D.vertexDistinct e
        refine ⟨e,ep,?_⟩
        rcases a with a|a <;> rcases b with b|b
        · exact (dv (Subtype.ext (a.trans b.symm))).elim
        · exact Or.inl ⟨Subtype.ext a,Subtype.ext b⟩
        · exact Or.inr ⟨Subtype.ext a,Subtype.ext b⟩
        · exact (dv (Subtype.ext (a.trans b.symm))).elim
      seam := seam
      rim := by
        intro e x h
        have eq := le_antisymm (h.2.2 (D.vertexStart e.val).val) (h.1.2 (D.vertexFinish e.val).val)
        have n : (D.vertexStart e.val).val≠(D.vertexFinish e.val).val :=
          fun h=>D.vertexDistinct e.val (Subtype.ext h)
        exact ⟨(rim _ _ h.1).2 (Or.inr ⟨_,n.symm,eq.symm⟩),
          (rim _ _ h.2).2 (Or.inr ⟨_,n,eq⟩)⟩
      noTriple := D.three_distinct_actual_primal_vertex_rooms_cannot_meet }
  have O (e : ↥D.primal) (x : X) :
      x∈actualNativeOpenRimSeam (seam e) ↔
        x∈P (D.vertexStart e.val)∩P (D.vertexFinish e.val) ∧ x∉D.nativeTreeCutLow := by
    let L : actualNativeAngularDiameter := ⟨-1,le_rfl,by norm_num⟩
    let U : actualNativeAngularDiameter := ⟨1,by norm_num,le_rfl⟩
    change (_∧ x∉({(seam e L).val,(seam e U).val}:Set X)) ↔ _
    constructor
    · rintro ⟨h,no⟩
      refine ⟨h,?_⟩
      intro l
      let t := (seam e).symm ⟨x,h⟩
      have read : (seam e t).val=x := congrArg Subtype.val ((seam e).apply_symm_apply ⟨x,h⟩)
      have m : (seam e t).val∈D.nativeTreeCutLow := read.symm ▸ l
      rcases (seamRead e t).1 m with atL|atU
      · exact no (Or.inl (read.symm.trans (congrArg (fun p=>(seam e p).val) (Subtype.ext atL : t=L))))
      · exact no (Or.inr (read.symm.trans (congrArg (fun p=>(seam e p).val) (Subtype.ext atU : t=U))))
    · rintro ⟨h,no⟩
      refine ⟨h,?_⟩
      rintro (el|eu)
      · exact no (el.symm ▸ (seamRead e L).2 (Or.inl rfl))
      · exact no (eu.symm ▸ (seamRead e U).2 (Or.inr rfl))
  obtain ⟨S,rS⟩ := B.the_entire_same_finite_native_separating_tree_of_rimmed_disk_rooms_is_one_actual_disk_with_only_its_true_open_seams_removed
    D.truePrimalWalk D.eachPrimalCut
  have entire : ActualNativeRimmedTreeDiskRooms.treeDiskRoomUnion (P:=P) Finset.univ=D.nativeTreeCutHigh := by
    rw [D.the_true_high_cut_is_the_union_of_its_closed_actual_maximal_weight_vertex_rooms]
    simp [P,ActualNativeRimmedTreeDiskRooms.treeDiskRoomUnion]
  refine ⟨S.trans (Homeomorph.setCongr entire),?_⟩
  change actualNativeDiskRimInCarrier S=D.nativeTreeCutHigh∩D.nativeTreeCutLow
  rw [rS]
  ext x
  constructor
  · rintro ⟨hr,no⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hr
    obtain ⟨_,hi⟩ := mem_iUnion.mp hi
    have hiQ : x∈P i := by obtain ⟨z,rfl⟩ := hi; exact (disk i _).property
    refine ⟨hiQ.1,?_⟩
    rcases (rim i x hiQ).1 hi with low|⟨j,jn,tie⟩
    · exact low
    · by_contra noLow
      have positive : 0<nativeCutWeight (R:=R) x i.val := by
        rcases hiQ.1 with ⟨k,h⟩|⟨e,_,h⟩
        · linarith only [h,hiQ.2 k]
        · change (3:ℝ)/4≤nativeCutWeight (R:=R) x (D.vertexStart e).val+
            nativeCutWeight (R:=R) x (D.vertexFinish e).val at h
          linarith only [h,hiQ.2 (D.vertexStart e).val,hiQ.2 (D.vertexFinish e).val]
      let j₀ : R.ActiveVertex := ⟨j,active x j (positive.trans_eq tie.symm)⟩
      have jj : i≠j₀ := fun eq=>jn (congrArg Subtype.val eq).symm
      have jQ : x∈P j₀ := ⟨hiQ.1,fun k=>(hiQ.2 k).trans_eq tie.symm⟩
      obtain ⟨e,et,eij⟩ := B.onlyNeighbors i j₀ jj ⟨x,hiQ,jQ⟩
      let e₀ : ↥D.primal := ⟨e,et⟩
      have hj : x∈P (D.vertexStart e)∩P (D.vertexFinish e) := by
        rcases eij with ⟨a,b⟩|⟨a,b⟩
        · rw [a,b]; exact ⟨hiQ,jQ⟩
        · rw [a,b]; exact ⟨jQ,hiQ⟩
      exact no ⟨e₀,Finset.mem_univ _,Finset.mem_univ _,(O e₀ x).2 ⟨hj,noLow⟩⟩
  · rintro ⟨high,low⟩
    have hx : x∈⋃i : R.ActiveVertex,P i :=
      D.the_true_high_cut_is_the_union_of_its_closed_actual_maximal_weight_vertex_rooms ▸ high
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    refine ⟨mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_univ _,(rim _ _ hi).2 (Or.inl low)⟩⟩,?_⟩
    rintro ⟨e,_,_,h⟩
    exact ((O e x).1 h).2 low

theorem the_same_original_native_tree_cotree_makes_the_whole_actual_angular_carrier_a_topological_sphere
    [T2Space X] [Nonempty X] [ChartedSpace OriginalNativeAnglePlane X]
    (D : ActualNativeAngularTreeCotree R) : Nonempty (X≃ₜ actualTopologicalAngularStandardSphere) := by
  obtain ⟨H,hR⟩ := the_entire_original_high_primal_cut_is_a_disk_whose_whole_rim_is_the_same_original_three_quarter_interface D
  obtain ⟨L,lR⟩ := D.the_entire_original_low_dual_cut_is_a_disk_with_the_true_global_three_quarter_level_as_its_own_whole_rim
  apply the_same_two_actual_closed_angular_disks_along_their_whole_native_rim_make_the_original_space_a_topological_sphere
    D.nativeTreeCutHigh D.nativeTreeCutLow D.the_native_primal_and_dual_three_quarter_tests_cover_the_same_carrier H L
  · intro z
    rw [←actualOriginalDiskRim_mem_iff H z,hR]
    exact ⟨fun h=>h.2,fun h=>⟨(H z).property,h⟩⟩
  · intro z
    rw [←actualOriginalDiskRim_mem_iff L z,lR]
    exact ⟨fun h=>h.1,fun h=>⟨h,(L z).property⟩⟩

end ActualNativeAngularTreeCotree
#print axioms ActualNativeAngularTreeCotree.the_entire_original_high_primal_cut_is_a_disk_whose_whole_rim_is_the_same_original_three_quarter_interface
#print axioms ActualNativeAngularTreeCotree.the_same_original_native_tree_cotree_makes_the_whole_actual_angular_carrier_a_topological_sphere
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
