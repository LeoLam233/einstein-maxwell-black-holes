import TOD6_HORIZON_ACTUAL_SEPARATED_CANDIDATE_MATCHES_ACTUAL_BRANCH
import TOD6_HORIZON_ACTUAL_SEPARATED_EXTERIOR_SIDE_WINDOW_HOMEOMORPH

open Set Filter
open scoped Topology
namespace EMClassification
variable {X : Type*} [TopologicalSpace X]
noncomputable section

/-- A local two-branch model of the original exterior, before any
global separated space is constructed. The neighborhood filter
at the ambient point is explicit in each field. -/
structure OriginalLocalExteriorBranchPair (E : Set X) (p : X) where
  pos : Set X
  neg : Set X
  window : Set X
  window_nhds : window ∈ 𝓝 p
  pos_open : IsOpen pos
  neg_open : IsOpen neg
  disjoint_sides : Disjoint pos neg
  pos_in : pos ⊆ E
  neg_in : neg ⊆ E
  cover : E ∩ window ⊆ pos ∪ neg
  pos_cofinal : ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ IsPreconnected (pos∩V)
  neg_cofinal : ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ IsPreconnected (neg∩V)

def originalExteriorSideLabels (E : Set X) (p : X) : Set (Set X) :=
  { V | ∃ B : OriginalLocalExteriorBranchPair E p,
      (V = B.pos ∨ V = B.neg) }

theorem original_local_exterior_any_label_equals_one_of_two_actual_germs
    (E : Set X) (p : X) (A : OriginalLocalExteriorBranchPair E p)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels E)) (hl : l.point = p) :
    (p ∈ closure A.pos ∧ l.germ = 𝓝[A.pos] p) ∨
    (p ∈ closure A.neg ∧ l.germ = 𝓝[A.neg] p) := by
  obtain ⟨D,hD,hCl,hG⟩ := l.actual
  rw [hl] at hD hCl hG
  obtain ⟨B,hB⟩ := hD
  rcases hB with h|h
  · subst D
    rcases original_corner_candidate_label_meets_one_actual_branch p B.pos A.pos A.neg A.window E
      hCl A.window_nhds B.pos_in A.cover with hp|hn
    · refine Or.inl ⟨closure_mono (fun _ h => h.2) hp,hG.trans ?_⟩
      exact original_corner_mutual_connected_chart_refinements_same_label p B.pos B.neg A.pos A.neg E
        B.pos_open B.neg_open A.pos_open A.neg_open B.disjoint_sides A.disjoint_sides
        B.pos_in A.pos_in B.window A.window B.window_nhds A.window_nhds B.cover A.cover
        B.pos_cofinal A.pos_cofinal hp
    · refine Or.inr ⟨closure_mono (fun _ h => h.2) hn,hG.trans ?_⟩
      exact original_corner_mutual_connected_chart_refinements_same_label p B.pos B.neg A.neg A.pos E
        B.pos_open B.neg_open A.neg_open A.pos_open B.disjoint_sides A.disjoint_sides.symm
        B.pos_in A.neg_in B.window A.window B.window_nhds A.window_nhds B.cover
        (by intro x hx; exact (A.cover hx).elim Or.inr Or.inl) B.pos_cofinal A.neg_cofinal hn
  · subst D
    rcases original_corner_candidate_label_meets_one_actual_branch p B.neg A.pos A.neg A.window E
      hCl A.window_nhds B.neg_in A.cover with hp|hn
    · refine Or.inl ⟨closure_mono (fun _ h => h.2) hp,hG.trans ?_⟩
      exact original_corner_mutual_connected_chart_refinements_same_label p B.neg B.pos A.pos A.neg E
        B.neg_open B.pos_open A.pos_open A.neg_open B.disjoint_sides.symm A.disjoint_sides
        B.neg_in A.pos_in B.window A.window B.window_nhds A.window_nhds
        (by intro x hx; exact (B.cover hx).elim Or.inr Or.inl) A.cover B.neg_cofinal A.pos_cofinal hp
    · refine Or.inr ⟨closure_mono (fun _ h => h.2) hn,hG.trans ?_⟩
      exact original_corner_mutual_connected_chart_refinements_same_label p B.neg B.pos A.neg A.pos E
        B.neg_open B.pos_open A.neg_open A.pos_open B.disjoint_sides.symm A.disjoint_sides.symm
        B.neg_in A.neg_in B.window A.window B.window_nhds A.window_nhds
        (by intro x hx; exact (B.cover hx).elim Or.inr Or.inl) (by intro x hx; exact (A.cover hx).elim Or.inr Or.inl)
        B.neg_cofinal A.neg_cofinal hn

end
end EMClassification
#print axioms EMClassification.original_local_exterior_any_label_equals_one_of_two_actual_germs
