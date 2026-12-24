import TOD6_OTHER_END_ACTUAL_FIXED_ORTHOGONAL_PROJECTION_R2
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
namespace EMClassification
noncomputable section

/-- If the boundary has stopped in the far tail then the original open
component fills its connected tail. No regularity of the boundary is
used here. -/
theorem other_end_actual_no_frontier_in_connected_tail_forces_tail_filling
    {X : Type*} [TopologicalSpace X] (T Ω : Set X)
    (hT : IsPreconnected T) (hHit : (T ∩ Ω).Nonempty)
    (hNo : Disjoint T (frontier Ω)) :
    T ⊆ Ω := by
  let U := interior Ω
  let V := (closure Ω)ᶜ
  have hCov : T ⊆ U ∪ V := by
    intro x hx
    by_cases h : x ∈ closure Ω
    · exact Or.inl (by
        by_contra hu
        exact Set.disjoint_left.mp hNo hx ⟨h,hu⟩)
    · exact Or.inr h
  have hDis : Disjoint U V := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact hy (subset_closure (interior_subset hx))
  rcases hT.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl hDis hCov with h|h
  · exact h.trans interior_subset
  · obtain ⟨x,hx⟩ := hHit
    exact False.elim ((h hx.1) (subset_closure hx.2))

/-- A Cartesian orthogonal projection sends the complement of every
bounded tail cutoff onto the whole plane: move along the same kernel
axis, not along a separately chosen radial line. -/
theorem other_end_actual_projection_of_remote_full_tail_is_univ
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : X →L[ℝ] Y) (hSur : Surjective P)
    (e : X) (he : e ≠ 0) (hKe : P e = 0) (r : ℝ) :
    P '' {x | r < ‖x‖} = Set.univ := by
  ext y
  simp only [mem_univ,iff_true]
  obtain ⟨x,hx⟩ := hSur y
  let s := (|r|+‖x‖+1)/‖e‖
  have he' : 0 < ‖e‖ := norm_pos_iff.mpr he
  have hs : 0 ≤ s := div_nonneg (by positivity) (norm_nonneg e)
  have hN : r < ‖x+s • e‖ := by
    have hT := norm_sub_le (x+s • e) x
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs] at hT
    have hs' : s*‖e‖ = |r|+‖x‖+1 := div_mul_cancel₀ _ he'.ne'
    linarith only [hT,hs',le_abs_self r]
  exact ⟨x+s • e,hN,by simp [map_add,map_smul,hKe,hx]⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_no_frontier_in_connected_tail_forces_tail_filling
#print axioms EMClassification.other_end_actual_projection_of_remote_full_tail_is_univ


