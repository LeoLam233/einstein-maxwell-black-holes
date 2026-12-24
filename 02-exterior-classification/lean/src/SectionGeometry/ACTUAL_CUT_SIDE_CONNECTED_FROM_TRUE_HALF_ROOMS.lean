import TOD4_S1_ACTUAL_ORIGINAL_COORIENTED_CUT_OPEN_SEPARATION_R3
import Mathlib.Topology.Connected.Clopen

open Set Filter Function
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The open side is one genuine complementary component:
every point of the connected cut sees a nonempty connected
half-room on that side, and the opposite side is open. -/
theorem actualS1_one_original_cut_side_preconnected_of_native_half_rooms
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (P F C : Set X) (Po : IsOpen P) (Fo : IsOpen F) (PF : Disjoint P F)
    (all : P∪F∪C=univ)
    (CC : IsPreconnected C) (Ccl : C⊆closure P)
    (localP : ∀ c∈C,∃ N : Set X,IsOpen N ∧ c∈N ∧ IsPreconnected (N∩P)) :
    IsPreconnected P := by
  classical
  let _ : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp CC
  intro u v uo vo cover U V
  by_contra N
  let L := P∩u
  let R := P∩v
  have Lo : IsOpen L := Po.inter uo
  have Ro : IsOpen R := Po.inter vo
  have distinct : Disjoint L R := Set.disjoint_left.mpr (fun x xL xR=>N ⟨x,xL.1,xL.2,xR.2⟩)
  have together : L∪R=P := by
    ext x; constructor
    · rintro (X|X)
      · exact X.1
      · exact X.1
    · intro X
      rcases cover X with U'|V'
      · exact Or.inl ⟨X,U'⟩
      · exact Or.inr ⟨X,V'⟩
  have ex (s : Set X) (c : X) (H : c∈closure s) (w : Set X) (Wo : IsOpen w) (Cw : c∈w) :
      (w∩s).Nonempty := by
    let _ : (𝓝[s] c).NeBot := mem_closure_iff_nhdsWithin_neBot.mp H
    have A : ∀ᶠ x in 𝓝 c,x∈w := Wo.eventually_mem Cw
    have B : ∀ᶠ x in 𝓝[s] c,x∈s := self_mem_nhdsWithin
    exact ((A.filter_mono nhdsWithin_le_nhds).and B).exists
  have only_one (c : C) : c.val∈closure L→c.val∉closure R := by
    intro l r
    obtain ⟨W,Wo,Wc,K⟩ := localP c.val c.property
    obtain ⟨x,X,Lx⟩ := ex L c.val l W Wo Wc
    obtain ⟨y,Y,Ry⟩ := ex R c.val r W Wo Wc
    have abr : (W∩P)⊆u∪v := fun _ Q=>cover Q.2
    obtain ⟨z,Z,Zu,Zv⟩ := K u v uo vo abr ⟨x,⟨X,Lx.1⟩,Lx.2⟩ ⟨y,⟨Y,Ry.1⟩,Ry.2⟩
    exact N ⟨z,Z.2,Zu,Zv⟩
  have sides (c : C) : c.val∈closure L∨c.val∈closure R := by
    have A := Ccl c.property
    rw [←together,closure_union] at A
    exact A
  let J : Set C := Subtype.val ⁻¹' closure L
  have Ja : J=(Subtype.val ⁻¹' closure R)ᶜ := by
    ext c
    exact ⟨only_one c,fun n=>(sides c).resolve_right n⟩
  have Jc : IsClosed J := isClosed_closure.preimage continuous_subtype_val
  have Jo : IsOpen J := Ja.symm ▸ (isClosed_closure.preimage continuous_subtype_val).isOpen_compl
  have closed_side (B other : Set X)
      (subP : B⊆P) (Oo : IsOpen other) (Dopp : Disjoint B other)
      (splitP : B∪other=P) (absent : ∀ c∈C,c∉closure B) : IsClosed B := by
    apply closure_eq_iff_isClosed.mp
    apply Subset.antisymm ?_ subset_closure
    intro x X
    have awayF : closure B⊆Fᶜ :=
      closure_minimal (fun y Y Q=>Set.disjoint_left.mp PF (subP Y) Q) Fo.isClosed_compl
    have awayO : closure B⊆otherᶜ :=
      closure_minimal (fun y Y Q=>Set.disjoint_left.mp Dopp Y Q) Oo.isClosed_compl
    have M : x∈P∪F∪C := by rw [all]; exact mem_univ _
    rcases M with (M|M)|M
    · rw [←splitP] at M
      exact M.resolve_right (awayO X)
    · exact (awayF X M).elim
    · exact (absent x M X).elim
  rcases isClopen_iff.mp (show IsClopen J from ⟨Jc,Jo⟩) with j|j
  · have A : ∀ x∈C,x∉closure L := by
      intro x Xc X
      have M : (⟨x,Xc⟩ : C)∈J := X
      rw [j] at M
      exact M
    have Lc := closed_side L R (fun _ p=>p.1) Ro distinct together A
    rcases isClopen_iff.mp (show IsClopen L from ⟨Lc,Lo⟩) with z|z
    · exact U.ne_empty z
    · obtain ⟨y,Y⟩ := V
      exact Set.disjoint_left.mp distinct (by rw [z]; exact mem_univ y) Y
  · have A : ∀ x∈C,x∉closure R := by
      intro x X
      have M : (⟨x,X⟩ : C)∈J := by rw [j]; exact mem_univ _
      exact only_one ⟨x,X⟩ M
    have Rc := closed_side R L (fun _ p=>p.1) Lo distinct.symm
      ((union_comm R L).trans together) A
    rcases isClopen_iff.mp (show IsClopen R from ⟨Rc,Ro⟩) with z|z
    · exact V.ne_empty z
    · obtain ⟨x,X⟩ := U
      exact Set.disjoint_left.mp distinct X (by rw [z]; exact mem_univ x)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_one_original_cut_side_preconnected_of_native_half_rooms