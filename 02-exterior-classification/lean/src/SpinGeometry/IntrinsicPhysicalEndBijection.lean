import C30RSeatSpin.CapAssembly

/-! A genuine homeomorphism of two open exteriors determines the entire
permutation of their geometric ends, including all inner labels. No map
or surjectivity on end labels is an input. The actual spherical cap collars
will construct all the elementary tail conditions below. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Topology
open scoped Topology BigOperators
noncomputable section

structure CofinalPhysicalEndBasis (X I:Type*) [TopologicalSpace X] where
  tail:I→ℕ→Set X
  openTail:∀i n,IsOpen (tail i n)
  connected:∀i n,IsConnected (tail i n)
  narrows:∀i,Antitone (tail i)
  separate:∀i j,i≠j→Disjoint (tail i 0) (tail j 0)
  compactCore:∀n,IsCompact (⋃i,tail i n)ᶜ
  missesCompact:∀i K,IsCompact K→∃n,Disjoint (tail i n) K

variable {X Y Z I J L:Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem a_connected_nonempty_tail_in_a_disjoint_open_union_has_a_single_owner
    (s:Set X) (c:IsConnected s) (u:I→Set X) (o:∀i,IsOpen (u i))
    (ds:∀i j,i≠j→Disjoint (u i) (u j)) (sub:s⊆⋃i,u i):
    ∃i,s⊆u i:=by
  classical
  obtain ⟨x,hx⟩:=c.1
  obtain ⟨i,xi⟩:=mem_iUnion.mp (sub hx)
  let v:=⋃j,⋃_h:j≠i,u j
  have vo:IsOpen v:=isOpen_iUnion (fun j=>isOpen_iUnion (fun _=>o j))
  have cover:s⊆u i∪v:=by
    intro z hz
    obtain ⟨k,hk⟩:=mem_iUnion.mp (sub hz)
    by_cases eq:k=i
    · exact Or.inl (eq ▸ hk)
    · exact Or.inr (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨eq,hk⟩⟩)
  have dis:Disjoint (u i) v:=by
    refine Set.disjoint_left.mpr ?_
    intro p hp hv
    obtain ⟨j,vj⟩:=mem_iUnion.mp hv
    obtain ⟨ji,hj⟩:=mem_iUnion.mp vj
    exact Set.disjoint_left.mp (ds i j (Ne.symm ji)) hp hj
  refine ⟨i,?_⟩
  intro y hy
  by_contra notIn
  have hyv:y∈v:=(cover hy).resolve_left notIn
  obtain ⟨z,_,zu,zv⟩:=c.2 (u i) v (o i) vo cover ⟨x,hx,xi⟩ ⟨y,hy,hyv⟩
  exact Set.disjoint_left.mp dis zu zv

def FollowsPhysicalLabel (A:CofinalPhysicalEndBasis X I) (B:CofinalPhysicalEndBasis Y J)
    (f:X→Y) (i:I) (j:J):Prop:=∀m,∃n,MapsTo f (A.tail i n) (B.tail j m)

theorem a_proper_exterior_homeomorphism_picks_its_own_unique_target_end
    (A:CofinalPhysicalEndBasis X I) (B:CofinalPhysicalEndBasis Y J) (h:X≃ₜY) (i:I):
    ∃j,FollowsPhysicalLabel A B h i j:=by
  classical
  have one (m:ℕ):∃n,∃j,MapsTo h (A.tail i n) (B.tail j m):=by
    let K:=(⋃j,B.tail j m)ᶜ
    have pre:IsCompact (h ⁻¹' K):=by
      have same:h ⁻¹' K=h.symm '' K:=by
        ext x
        constructor
        · intro z;exact ⟨h x,z,h.symm_apply_apply x⟩
        · rintro ⟨y,hy,rfl⟩;simpa only [mem_preimage,h.apply_symm_apply] using hy
      rw [same]
      exact (B.compactCore m).image h.symm.continuous
    obtain ⟨n,away⟩:=A.missesCompact i _ pre
    have sub:h '' A.tail i n⊆⋃j,B.tail j m:=by
      rintro _ ⟨x,hx,rfl⟩
      by_contra no
      exact Set.disjoint_left.mp away hx no
    have dis (a b:J) (ne:a≠b):Disjoint (B.tail a m) (B.tail b m):=
      (B.separate a b ne).mono (B.narrows a (Nat.zero_le _)) (B.narrows b (Nat.zero_le _))
    obtain ⟨j,jh⟩:=a_connected_nonempty_tail_in_a_disjoint_open_union_has_a_single_owner
      _ ((A.connected i n).image h h.continuous.continuousOn) _ (fun j=>B.openTail j m) dis sub
    exact ⟨n,j,fun _ xx=>jh ⟨_,xx,rfl⟩⟩
  choose n j own using one
  refine ⟨j 0,?_⟩
  intro m
  obtain ⟨x,xf⟩:=(A.connected i (max (n 0) (n m))).1
  have left:=own 0 (A.narrows i (le_max_left _ _) xf)
  have right:=B.narrows (j m) (Nat.zero_le m) (own m (A.narrows i (le_max_right _ _) xf))
  have id:j m=j 0:=by
    by_contra no
    exact Set.disjoint_left.mp (B.separate _ _ no) right left
  exact ⟨n m,id ▸ own m⟩

theorem two_cofinal_image_labels_of_one_connected_end_are_equal
    (A:CofinalPhysicalEndBasis X I) (B:CofinalPhysicalEndBasis Y J) (f:X→Y)
    {i:I} {j k:J} (hj:FollowsPhysicalLabel A B f i j) (hk:FollowsPhysicalLabel A B f i k):j=k:=by
  obtain ⟨n,hn⟩:=hj 0
  obtain ⟨m,hm⟩:=hk 0
  obtain ⟨x,xm⟩:=(A.connected i (max n m)).1
  by_contra ne
  exact Set.disjoint_left.mp (B.separate j k ne) (hn (A.narrows i (le_max_left _ _) xm)) (hm (A.narrows i (le_max_right _ _) xm))

theorem cofinal_physical_labels_compose
    (A:CofinalPhysicalEndBasis X I) (B:CofinalPhysicalEndBasis Y J) (C:CofinalPhysicalEndBasis Z L)
    (f:X→Y) (g:Y→Z) {i:I}{j:J}{k:L}
    (hj:FollowsPhysicalLabel A B f i j) (hk:FollowsPhysicalLabel B C g j k):
    FollowsPhysicalLabel A C (g ∘ f) i k:=by
  intro n
  obtain ⟨m,mh⟩:=hk n
  obtain ⟨p,ph⟩:=hj m
  exact ⟨p,mh.comp ph⟩

theorem actual_homeomorphism_gives_a_bijection_of_all_original_cogerm_ends_with_its_inverse_on_every_label
    (A:CofinalPhysicalEndBasis X I) (B:CofinalPhysicalEndBasis Y J) (h:X≃ₜY):
    ∃!e:I≃J,(∀i,FollowsPhysicalLabel A B h i (e i)) ∧
      ∀j,FollowsPhysicalLabel B A h.symm j (e.symm j):=by
  classical
  choose a ha using a_proper_exterior_homeomorphism_picks_its_own_unique_target_end A B h
  choose b hb using a_proper_exterior_homeomorphism_picks_its_own_unique_target_end B A h.symm
  have invl(i:I):b (a i)=i:=by
    have joined:=cofinal_physical_labels_compose A B A h h.symm (ha i) (hb (a i))
    have ident:FollowsPhysicalLabel A A (h.symm ∘ h) i i:=by
      intro n;exact ⟨n,by intro x hx;simpa using hx⟩
    exact two_cofinal_image_labels_of_one_connected_end_are_equal A A _ joined ident
  have invr(j:J):a (b j)=j:=by
    have joined:=cofinal_physical_labels_compose B A B h.symm h (hb j) (ha (b j))
    have ident:FollowsPhysicalLabel B B (h ∘ h.symm) j j:=by
      intro n;exact ⟨n,by intro x hx;simpa using hx⟩
    exact two_cofinal_image_labels_of_one_connected_end_are_equal B B _ joined ident
  let e:I≃J:=⟨a,b,invl,invr⟩
  refine ⟨e,⟨ha,hb⟩,?_⟩
  intro e' spec
  apply Equiv.ext
  intro i
  exact two_cofinal_image_labels_of_one_connected_end_are_equal A B h (spec.1 i) (ha i)

#print axioms actual_homeomorphism_gives_a_bijection_of_all_original_cogerm_ends_with_its_inverse_on_every_label
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin