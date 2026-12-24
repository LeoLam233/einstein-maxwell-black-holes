import TOD4_GRAPH_FACE_ACTUAL_RINDLER_RADIAL_COVERAGE_R3
import TOD4_S1_ACTUAL_CUT_SIDE_CONNECTED_FROM_TRUE_HALF_ROOMS

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The two physical signed corner coordinates of one spacelike
graph move strictly together in its true z coordinate. The
positive quadrant cuts this same graph in a single upper ray;
its actual edge is the maximum of the two zero sheets. -/
theorem actualS1_original_corner_graph_edge_is_same_max_of_two_roots
    (u : ℝ→ℝ) (l r a b : ℝ) (aI : a∈Icc l r) (bI : b∈Icc l r)
    (uC : ContinuousOn u (Icc l r))
    (uD : ∀ t∈Ioo l r,DifferentiableAt ℝ u t)
    (uS : ∀ t∈Ioo l r,|deriv u t|<1)
    (AZ : a+u a=0) (BZ : b-u b=0) :
    let A := fun z=>z+u z
    let B := fun z=>z-u z
    (∀ z∈Icc l r,(0<A z ∧ 0<B z↔max a b<z)) ∧
    (∀ z∈Icc l r,(0≤A z ∧ 0≤B z ∧ (A z=0∨B z=0)↔z=max a b)) := by
  intro A B
  have AS : StrictMonoOn A (Icc l r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc l r) (continuous_id.continuousOn.add uC)
    intro t T
    rw [interior_Icc] at T
    have D := ((hasDerivAt_id t).add (uD t T).hasDerivAt).deriv
    change deriv A t=1+deriv u t at D
    change 0<deriv A t
    rw [D]
    linarith only [(abs_lt.mp (uS t T)).1]
  have BS : StrictMonoOn B (Icc l r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc l r) (continuous_id.continuousOn.sub uC)
    intro t T
    rw [interior_Icc] at T
    have D := ((hasDerivAt_id t).sub (uD t T).hasDerivAt).deriv
    change deriv B t=1-deriv u t at D
    change 0<deriv B t
    rw [D]
    linarith only [(abs_lt.mp (uS t T)).2]
  have read (f : ℝ→ℝ) (s z : ℝ) (S : s∈Icc l r) (Z : z∈Icc l r)
      (M : StrictMonoOn f (Icc l r)) (S0 : f s=0) :
      (0<f z↔s<z) ∧ (0≤f z↔s≤z) ∧ (f z=0↔z=s) := by
    have E : (f z=0↔z=s) := ⟨fun X=>M.injOn Z S (X.trans S0.symm),fun X=>X.symm ▸ S0⟩
    refine ⟨?_,?_,E⟩
    · exact ⟨fun X=> (M.lt_iff_lt S Z).mp (S0.symm ▸ X),
        fun X=>S0 ▸ M S Z X⟩
    · exact ⟨fun X=> (M.le_iff_le S Z).mp (S0.symm ▸ X),
        fun X=>S0 ▸ M.monotoneOn S Z X⟩
  refine ⟨?_,?_⟩
  · intro z Z
    rw [(read A a z aI Z AS AZ).1,(read B b z bI Z BS BZ).1,max_lt_iff]
  · intro z Z
    obtain ⟨_,AL,AE⟩ := read A a z aI Z AS AZ
    obtain ⟨_,BL,BE⟩ := read B b z bI Z BS BZ
    rw [AL,BL,AE,BE]
    constructor
    · rintro ⟨L,R,E|E⟩
      · exact E.trans (max_eq_left (E ▸ R)).symm
      · exact E.trans (max_eq_right (E ▸ L)).symm
    · rintro rfl
      refine ⟨le_max_left _ _,le_max_right _ _,?_⟩
      rcases le_total a b with ab|ba
      · exact Or.inr (max_eq_right ab)
      · exact Or.inl (max_eq_left ba)

/-- Compactness of the actual edge plus the connected label
rooms supplied by the local max graph gives finitely many
components of that very edge. The neighborhoods and components
both carry the original subspace topology. -/
theorem actualS1_original_compact_edge_has_finitely_many_same_components
    {M : Type*} [TopologicalSpace M] (K : Set M) (Kc : IsCompact K)
    (rooms : ∀ x : K,∃ U : Set K,IsOpen U ∧ x∈U ∧ IsPreconnected U) :
    (range (connectedComponentIn (univ : Set K))).Finite := by
  classical
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp Kc
  choose U Uo UK UC using rooms
  obtain ⟨S,SC⟩ := isCompact_univ.elim_finite_subcover U Uo
    (fun x _=>mem_iUnion.mpr ⟨x,UK x⟩)
  let f := connectedComponentIn (univ : Set K)
  apply ((S.finite_toSet).image f).subset
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,Y⟩ := mem_iUnion.mp (SC (mem_univ x))
  obtain ⟨s,YS⟩ := mem_iUnion.mp Y
  have B := (UC y).subset_connectedComponentIn (UK y) (subset_univ (U y))
  have X : x∈f y := B YS
  exact ⟨y,s,(connectedComponentIn_eq X)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_corner_graph_edge_is_same_max_of_two_roots
#print axioms EMClassification.Tod4.actualS1_original_compact_edge_has_finitely_many_same_components