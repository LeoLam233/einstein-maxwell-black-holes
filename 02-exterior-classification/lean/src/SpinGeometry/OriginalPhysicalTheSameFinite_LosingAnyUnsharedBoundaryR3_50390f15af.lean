import C30RSeatSpin.OriginalPhysicalEveryConnectedProperRoomOfTheSameSeparatingNativeTreeHasOneUniqueNextPhysicalAttachmentR2
import C30RSeatSpin.OriginalPhysicalTwoActualClosedDiskPiecesGlueAlongTheirCommonNativeSeamWithoutDroppingItsOriginalEndpoints

/-! Attach the actual disk rooms in the same original separating tree.
The invariant is pointwise: the union is one disk, and its rim consists
of all original disk-rim points except the interiors of the seams
already used. The nonintersection of three original rooms prevents a
later seam from touching an earlier interior seam. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology
open scoped Topology
noncomputable section
set_option autoImplicit false
universe u v w
variable {V : Type u} {E : Type v} {X : Type w} [TopologicalSpace X]

structure ActualNativeRimmedTreeDiskRooms
    (a b : E→V) (T : Finset E) (P : V→Set X) (disk : ∀x,ActualAngularClosedDisk≃ₜ P x) where
  noLoop : ∀ e∈T,a e≠b e
  onlyNeighbors : ∀x y,x≠y→(P x∩P y).Nonempty→
    ∃ e∈T,(a e=x ∧ b e=y)∨(a e=y ∧ b e=x)
  seam : ∀e : ↥T,actualNativeAngularDiameter≃ₜ ↥(P (a e.val)∩P (b e.val) : Set X)
  rim : ∀e : ↥T,P (a e.val)∩P (b e.val)⊆
    actualNativeDiskRimInCarrier (disk (a e.val))∩actualNativeDiskRimInCarrier (disk (b e.val))
  noTriple : ∀i j k,i≠j→i≠k→j≠k→∀x∈P i,x∈P j→x∈P k→False

namespace ActualNativeRimmedTreeDiskRooms
variable {a b : E→V} {T : Finset E} {P : V→Set X} {disk : ∀x,ActualAngularClosedDisk≃ₜ P x}
variable (B : ActualNativeRimmedTreeDiskRooms a b T P disk)

def treeDiskRoomUnion (J : Finset V) : Set X := ⋃v∈J,P v

def treeDiskRimUnion (J : Finset V) : Set X := ⋃v∈J,actualNativeDiskRimInCarrier (disk v)

def treeAlreadyUsedOpenSeams (J : Finset V) : Set X :=
  {x | ∃e : ↥T,a e.val∈J ∧ b e.val∈J ∧ x∈actualNativeOpenRimSeam (B.seam e)}

def ActualAssembledTreeDisk (J : Finset V) : Prop :=
  ∃ A : ActualAngularClosedDisk≃ₜ treeDiskRoomUnion (P:=P) J,
    actualNativeDiskRimInCarrier A=treeDiskRimUnion (disk:=disk) J \ B.treeAlreadyUsedOpenSeams J

private theorem actual_native_disk_rim_lies_in_its_own_disk
    {P₀ : Set X} (D : ActualAngularClosedDisk≃ₜ P₀) :
    actualNativeDiskRimInCarrier D⊆P₀ := by
  rintro x ⟨t,rfl⟩
  exact (D _).property

private theorem a_single_actual_tree_room_is_its_own_assembled_disk (v : V) :
    B.ActualAssembledTreeDisk {v} := by
  classical
  have room : P v=treeDiskRoomUnion (P:=P) {v} := by
    ext x
    simp [treeDiskRoomUnion]
  have rim : treeDiskRimUnion (disk:=disk) {v}=actualNativeDiskRimInCarrier (disk v) := by
    ext x
    simp [treeDiskRimUnion]
  have no : B.treeAlreadyUsedOpenSeams {v}=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨e,ea,eb,_⟩
    exact B.noLoop e.val e.property ((Finset.mem_singleton.mp ea).trans (Finset.mem_singleton.mp eb).symm)
  refine ⟨(disk v).trans (Homeomorph.setCongr room),?_⟩
  rw [rim,no,sdiff_empty]
  rfl

theorem attaching_one_actual_native_disk_to_an_assembled_room_preserves_all_and_only_the_unshared_original_rim
    [T2Space X] [DecidableEq V]
    (J : Finset V) (v : V) (vo : v∉J) {e : E} (et : e∈T)
    (ea : actualNativeTreeAttachesAlong a b J v e)
    (single : ∀f∈T,actualNativeTreeAttachesAlong a b J v f→f=e)
    (ready : B.ActualAssembledTreeDisk J) :
    B.ActualAssembledTreeDisk (insert v J) := by
  classical
  let I : ↥T := ⟨e,et⟩
  let P₀ := treeDiskRoomUnion (P:=P) J
  let P₁ := P v
  let Q₀ := treeDiskRimUnion (disk:=disk) J
  let Q₁ := actualNativeDiskRimInCarrier (disk v)
  let Z₀ := B.treeAlreadyUsedOpenSeams J
  let Z₁ := actualNativeOpenRimSeam (B.seam I)
  obtain ⟨A,aRim⟩ := ready
  have room (w : V) (hw : w∈J) : P w⊆P₀ := fun x hx=>
    mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hw,hx⟩⟩
  have rim (w : V) (hw : w∈J) : actualNativeDiskRimInCarrier (disk w)⊆Q₀ := fun x hx=>
    mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hw,hx⟩⟩
  have oo : P (a e)∩P (b e)=P₀∩P₁ := by
    ext x
    constructor
    · rintro ⟨pa,pb⟩
      rcases ea with ⟨h,old⟩|⟨h,old⟩
      · exact ⟨room _ old pb,show x∈P v from h ▸ pa⟩
      · exact ⟨room _ old pa,show x∈P v from h ▸ pb⟩
    · rintro ⟨hx,pv⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      obtain ⟨ji,xj⟩ := mem_iUnion.mp hj
      have jv : j≠v := fun eq=>vo (eq ▸ ji)
      obtain ⟨f,ft,read⟩ := B.onlyNeighbors j v jv ⟨x,xj,pv⟩
      rcases read with ⟨p,q⟩|⟨p,q⟩
      · have fe := single f ft (Or.inr ⟨q,p.symm ▸ ji⟩)
        rw [←fe,p,q]
        exact ⟨xj,pv⟩
      · have fe := single f ft (Or.inl ⟨p,q.symm ▸ ji⟩)
        rw [←fe,p,q]
        exact ⟨pv,xj⟩
  let C := (B.seam I).trans (Homeomorph.setCongr oo)
  have openRead : actualNativeOpenRimSeam C=Z₁ := by
    unfold actualNativeOpenRimSeam
    change (P₀∩P₁) \ actualNativeSeamEndpoints C=(P (a e)∩P (b e)) \ actualNativeSeamEndpoints (B.seam I)
    have tips : actualNativeSeamEndpoints C=actualNativeSeamEndpoints (B.seam I) := rfl
    rw [tips,oo]
  have noOld (x : X) (newSide : x∈P₁) : x∉Z₀ := by
    rintro ⟨i,ia,ib,xopen⟩
    have av : a i.val≠v := fun eq=>vo (eq ▸ ia)
    have bv : b i.val≠v := fun eq=>vo (eq ▸ ib)
    exact B.noTriple (a i.val) (b i.val) v (B.noLoop i.val i.property) av bv x
      xopen.1.1 xopen.1.2 newSide
  have sameRims : P₀∩P₁⊆actualNativeDiskRimInCarrier A∩Q₁ := by
    intro x j
    have side : x∈P (a e)∩P (b e) := oo.symm ▸ j
    obtain ⟨pa,pb⟩ := B.rim I side
    have together : x∈Q₀∩Q₁ := by
      rcases ea with ⟨h,old⟩|⟨h,old⟩
      · exact ⟨rim _ old pb,show x∈actualNativeDiskRimInCarrier (disk v) from h ▸ pa⟩
      · exact ⟨rim _ old pa,show x∈actualNativeDiskRimInCarrier (disk v) from h ▸ pb⟩
    exact ⟨aRim.symm ▸ ⟨together.1,noOld x j.2⟩,together.2⟩
  obtain ⟨D,dr⟩ := two_actual_closed_native_disks_with_their_common_intrinsic_marked_rim_interval_glue_to_one_disk_removing_only_its_open_seam
    A (disk v) C sameRims
  have plusRoom : P₀∪P₁=treeDiskRoomUnion (P:=P) (insert v J) := by
    ext x
    simp only [treeDiskRoomUnion,mem_union,mem_iUnion,Finset.mem_insert,P₀,P₁]
    constructor
    · rintro (⟨j,inJ,h⟩|h)
      · exact ⟨j,Or.inr inJ,h⟩
      · exact ⟨v,Or.inl rfl,h⟩
    · rintro ⟨j,(rfl|inJ),h⟩
      · exact Or.inr h
      · exact Or.inl ⟨j,inJ,h⟩
  have plusRim : Q₀∪Q₁=treeDiskRimUnion (disk:=disk) (insert v J) := by
    ext x
    simp only [treeDiskRimUnion,mem_union,mem_iUnion,Finset.mem_insert,Q₀,Q₁]
    constructor
    · rintro (⟨j,inJ,h⟩|h)
      · exact ⟨j,Or.inr inJ,h⟩
      · exact ⟨v,Or.inl rfl,h⟩
    · rintro ⟨j,(rfl|inJ),h⟩
      · exact Or.inr h
      · exact Or.inl ⟨j,inJ,h⟩
  have plusOpen : Z₀∪Z₁=B.treeAlreadyUsedOpenSeams (insert v J) := by
    ext x
    constructor
    · rintro (⟨i,ia,ib,ix⟩|h)
      · exact ⟨i,Finset.mem_insert_of_mem ia,Finset.mem_insert_of_mem ib,ix⟩
      · refine ⟨I,?_ ,?_ ,h⟩
        · rcases ea with ⟨eq,_⟩|⟨_,h⟩
          · exact Finset.mem_insert.mpr (Or.inl eq)
          · exact Finset.mem_insert_of_mem h
        · rcases ea with ⟨_,h⟩|⟨eq,_⟩
          · exact Finset.mem_insert_of_mem h
          · exact Finset.mem_insert.mpr (Or.inl eq)
    · rintro ⟨i,ia,ib,hx⟩
      rcases Finset.mem_insert.mp ia with h|h <;> rcases Finset.mem_insert.mp ib with k|k
      · exact (B.noLoop i.val i.property (h.trans k.symm)).elim
      · have eq := single i.val i.property (Or.inl ⟨h,k⟩)
        have full : i=I := Subtype.ext eq
        exact Or.inr (show x∈actualNativeOpenRimSeam (B.seam I) from full ▸ hx)
      · have eq := single i.val i.property (Or.inr ⟨k,h⟩)
        have full : i=I := Subtype.ext eq
        exact Or.inr (show x∈actualNativeOpenRimSeam (B.seam I) from full ▸ hx)
      · exact Or.inl ⟨i,h,k,hx⟩
  have ordinary :
      ((Q₀\Z₀)∪Q₁) \ Z₁=(Q₀∪Q₁) \ (Z₀∪Z₁) := by
    ext x
    constructor
    · rintro ⟨(⟨h,o⟩|h),p⟩
      · exact ⟨Or.inl h,fun bad=>bad.elim o p⟩
      · exact ⟨Or.inr h,fun bad=>bad.elim (noOld x (actual_native_disk_rim_lies_in_its_own_disk _ h)) p⟩
    · rintro ⟨(h|h),p⟩
      · exact ⟨Or.inl ⟨h,fun bad=>p (Or.inl bad)⟩,fun bad=>p (Or.inr bad)⟩
      · exact ⟨Or.inr h,fun bad=>p (Or.inr bad)⟩
  let D' := D.trans (Homeomorph.setCongr plusRoom)
  refine ⟨D',?_⟩
  change actualNativeDiskRimInCarrier D=(treeDiskRimUnion (disk:=disk) (insert v J)) \
    B.treeAlreadyUsedOpenSeams (insert v J)
  rw [dr,aRim,openRead]
  change ((Q₀\Z₀)∪Q₁) \ Z₁=_
  rw [ordinary,plusRim,plusOpen]

theorem the_entire_same_finite_native_separating_tree_of_rimmed_disk_rooms_is_one_actual_disk_with_only_its_true_open_seams_removed
    [T2Space X] [Fintype V] [Nonempty V] [DecidableEq V] [DecidableEq E]
    (whole : ∀x y,originalSelectedNativeWalk a b T x y)
    (cut : ∀e∈T,¬originalSelectedNativeWalk a b (T.erase e) (a e) (b e)) :
    B.ActualAssembledTreeDisk Finset.univ := by
  classical
  let Good : Finset (Finset V) :=
    (Finset.univ : Finset V).powerset.filter (fun J=>J.Nonempty ∧ ActualNativeConnectedSubroom a b T J ∧
      B.ActualAssembledTreeDisk J)
  let v : V := Classical.choice inferInstance
  have live : Good.Nonempty := by
    refine ⟨{v},Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),?_⟩⟩
    refine ⟨⟨v,Finset.mem_singleton_self _⟩,?_ ,B.a_single_actual_tree_room_is_its_own_assembled_disk v⟩
    intro a b ha hb
    rw [Finset.mem_singleton.mp ha,Finset.mem_singleton.mp hb]
    exact Relation.EqvGen.refl _
  obtain ⟨J,Jg,maximal⟩ := Finset.exists_max_image Good Finset.card live
  obtain ⟨_,jne,jc,ja⟩ := Finset.mem_filter.mp Jg
  by_cases eq : J=Finset.univ
  · exact eq ▸ ja
  · have extra : ∃x : V,x∉J := by
      by_contra! no
      exact eq (Finset.eq_univ_iff_forall.mpr no)
    obtain ⟨x,xout,e,et,ea,single,more⟩ :=
      every_connected_proper_actual_native_tree_room_has_a_new_vertex_with_exactly_one_attachment_and_stays_connected_after_adding_it
        a b T J whole cut jne extra jc
    have attached := B.attaching_one_actual_native_disk_to_an_assembled_room_preserves_all_and_only_the_unshared_original_rim
      J x xout et ea single ja
    have new : insert x J∈Good := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),⟨x,Finset.mem_insert_self _ _⟩,more,attached⟩
    have greater : J.card < (insert x J).card := by
      rw [Finset.card_insert_of_notMem xout]
      omega
    exact (not_lt_of_ge (maximal _ new) greater).elim

end ActualNativeRimmedTreeDiskRooms
#print axioms ActualNativeRimmedTreeDiskRooms.attaching_one_actual_native_disk_to_an_assembled_room_preserves_all_and_only_the_unshared_original_rim
#print axioms ActualNativeRimmedTreeDiskRooms.the_entire_same_finite_native_separating_tree_of_rimmed_disk_rooms_is_one_actual_disk_with_only_its_true_open_seams_removed
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
