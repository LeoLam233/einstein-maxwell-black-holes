import TOD4_S1_ACTUAL_GROWING_LENGTH_WINDOWS_FROM_SAME_FINITE_ARCS_R3

open Set Filter Function Topology Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- For the same jointly continuous original motion, every open
physical near-diagonal condition holding on the compact source
at zero holds for the entire compact carrier up to one positive
clock. In particular one can choose the actual auxiliary-log room
before selecting a common inward snapshot. -/
theorem actualS1_true_compact_inward_motion_keeps_every_given_open_diagonal_room_for_one_uniform_clock
    {X L M : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace L] [TopologicalSpace M]
    (k : X→L) (kc : Continuous k) (π : L→M) (pc : Continuous π)
    (r : ℝ) (r0 : 0<r) (b : X×Icc (0:ℝ) r→L) (bc : Continuous b)
    (init : ∀ x,b (x,⟨0,le_rfl,r0.le⟩)=k x)
    (W : Set (M×M)) (Wo : IsOpen W) (start : ∀ x,(π (k x),π (k x))∈W) :
    ∃ δ>0,δ≤r∧∀ (x : X) (t : Icc (0:ℝ) r),t.val≤δ→(π (b (x,t)),π (k x))∈W := by
  let T := Icc (0:ℝ) r
  let z : T := ⟨0,le_rfl,r0.le⟩
  let F : X×T→M×M := fun w=>(π (b w),π (k w.1))
  have FC : Continuous F := (pc.comp bc).prodMk (pc.comp (kc.comp continuous_fst))
  let C := F ⁻¹' W
  have Co : IsOpen C := Wo.preimage FC
  have I : (univ : Set X)×ˢ({z} : Set T)⊆C := by
    rintro ⟨x,t⟩ ⟨_,Z⟩
    rcases mem_singleton_iff.mp Z with rfl
    change (π (b (x,z)),π (k x))∈W
    rw [init x]
    exact start x
  obtain ⟨A,B,_,Bo,UA,zB,AB⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton Co I
  obtain ⟨ε,ε0,H⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Bo.mem_nhds (zB (mem_singleton _)))
  let δ := min ε r
  refine ⟨δ,lt_min ε0 r0,min_le_right _ _,fun x t h=>?_⟩
  have Tε : t∈closedBall z ε := by
    change dist (t.val) 0≤ε
    rw [Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]
    exact h.trans (min_le_left _ _)
  exact AB ⟨UA (mem_univ x),H Tε⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_compact_inward_motion_keeps_every_given_open_diagonal_room_for_one_uniform_clock
