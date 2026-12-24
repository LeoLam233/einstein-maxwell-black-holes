import TOD6_OTHER_END_OPEN_ARRIVAL_EXACT_INFIMUM
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Monotone
open Set Filter Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]

theorem other_end_causal_front_closed_over_original_compact_sphere
    (R : X → Y → Prop) (hR : IsClosed {p : X×Y | R p.1 p.2}) :
    IsClosed {x | ∃ y, R x y} := by
  have h := isClosedMap_fst_of_compactSpace (X:=X) (Y:=Y) _ hR
  have hEq : Prod.fst '' {p : X × Y | R p.1 p.2} = {x | ∃ y, R x y} := by
    ext x
    constructor
    · rintro ⟨⟨p,y⟩,hp,rfl⟩
      exact ⟨y,hp⟩
    · rintro ⟨y,hy⟩
      exact ⟨(x,y),hy,rfl⟩
  rwa [hEq] at h

theorem other_end_causal_arrival_exact_threshold
    (A C : Set ℝ) (hne : A.Nonempty) (hbd : BddBelow A) (ho : IsOpen A)
    (hup : ∀ {s t : ℝ}, s ∈ A → s < t → t ∈ A)
    (hCA : A ⊆ C) (hC : IsClosed C)
    (hPush : ∀ {s t : ℝ}, s ∈ C → s < t → t ∈ A) (t : ℝ) :
    sInf A ≤ t ↔ t ∈ C := by
  have hAc : sInf A ∈ C := by
    have h := closure_mono hCA (csInf_mem_closure hne hbd)
    rwa [hC.closure_eq] at h
  constructor
  · intro ht
    rcases ht.lt_or_eq with hl | he
    · exact hCA ((other_end_open_upward_arrival_exact_infimum A hne hbd ho hup t).mp hl)
    · exact he ▸ hAc
  · intro ht
    by_contra! hta
    obtain ⟨u,htu,hua⟩ := exists_between hta
    exact (not_lt_of_ge (csInf_le hbd (hPush ht htu))) hua

end
end EMClassification
#print axioms EMClassification.other_end_causal_front_closed_over_original_compact_sphere
#print axioms EMClassification.other_end_causal_arrival_exact_threshold