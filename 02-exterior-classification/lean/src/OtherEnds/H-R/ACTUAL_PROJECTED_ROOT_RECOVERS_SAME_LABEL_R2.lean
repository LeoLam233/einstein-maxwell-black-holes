import TOD6_OTHER_END_ACTUAL_VERTICAL_ROOT_LIFTS_TO_SAME_COMPONENT_CLOSURE
import TOD6_OTHER_END_ACTUAL_TWO_ROOT_BOUNDARY_PROJ_INJ
import TOD6_OTHER_END_ACTUAL_INTRINSIC_PROJECTED_ROOT_PRESSURE_FROM_SAME_ROOM
import TOD6_HORIZON_ACTUAL_SEPARATED_EXTERIOR_SIDE_WINDOW_HOMEOMORPH
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Only labels on the same selected side are recovered by the physical
projected maximum-root section. The equality of germs is used after
identifying the exact marked coordinate; equal ambient basepoints alone
would not suffice. -/
theorem other_end_actual_projected_root_section_recovers_same_original_label
    {M : Type*} [TopologicalSpace M] {sheets : M → Set (Set M)}
    (j : SpaceModel → M) (A : Set M)
    (x : SpaceModel) (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel)
    (π : SpaceModel →L[ℝ] LabelPlane) (hπ : ∀ u, π (E u) = u.1)
    (P : Set LabelPlane) (I : Set ℝ) (s t : LabelPlane → ℝ)
    (f g : SpaceModel → ℝ)
    (hRoot : ∀ y ∈ P, s y ∈ I ∧ f (x+E (y,s y)) = 0 ∧
      t y ∈ I ∧ g (x+E (y,t y)) = 0 ∧
      StrictMonoOn (fun z => f (x+E (y,z))) I ∧ StrictMonoOn (fun z => g (x+E (y,z))) I)
    (L : LabelPlane → OriginalExteriorSideGerm sheets)
    (hL : ∀ y ∈ P, (L y).point = j (x+E (y,max (s y) (t y))) ∧
      (L y).germ = 𝓝[A] (L y).point)
    (q : OriginalExteriorSideGerm sheets) (v : SpaceModel)
    (hQ : q.point = j v) (hG : q.germ = 𝓝[A] q.point)
    (y : LabelPlane) (z : ℝ) (hy : y ∈ P) (hz : z ∈ I) (hV : v = x+E (y,z))
    (hS : 0 ≤ f v ∧ 0 ≤ g v ∧ (f v = 0 ∨ g v = 0)) :
    L (π v-π x) = q := by
  have hY : π v-π x = y := by rw [hV,map_add,hπ]; abel
  rw [hY]
  obtain ⟨hs,hf,ht,hg,hF,hG'⟩ := hRoot y hy
  have he := other_end_actual_two_active_axis_roots_read_whole_side
    (fun z => f (x+E (y,z))) (fun z => g (x+E (y,z))) (s y) (t y) I
    hs ht hf hg hF hG'
  have hz' : z = max (s y) (t y) := (he z hz).2.mp (by simpa only [hV] using hS)
  obtain ⟨hP,hPL⟩ := hL y hy
  apply original_exterior_side_germs_eq_on_point_and_filter
  · rw [hP,hQ,hV,hz']
  · rw [hPL,hG,hP,hQ,hV,hz']

end
end EMClassification
#print axioms EMClassification.other_end_actual_projected_root_section_recovers_same_original_label
