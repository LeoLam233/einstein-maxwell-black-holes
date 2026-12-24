import TOD6_OTHER_END_ACTUAL_SINGLE_CONNECTED_SIDE_FORCES_LABEL_R3
import TOD6_OTHER_END_ACTUAL_OPEN_ROOM_CENTER_JETS_SWITCHED_LIP_R3
import Mathlib.Tactic.Linarith
open Set Filter Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- A real straightened ordinary room gives arbitrarily small
preconnected exterior intersections, by taking the *same* convex
coordinates and projecting back to the original manifold. -/
theorem other_end_actual_straightened_half_room_pays_connected_refinements
    {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace M]
    (D : Set M) (p : M) (j : X → M) (ℓ : X →L[ℝ] ℝ)
    (hMap : map j (𝓝 (0:X)) = 𝓝 p)
    (hC : ∃ d > 0, ContinuousOn j (ball 0 d))
    (hSigned : ∀ᶠ y in 𝓝 (0:X), j y ∈ D ↔ 0 < ℓ y) :
    ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ IsPreconnected (D ∩ V) := by
  intro U hU
  have hJ : j ⁻¹' U ∈ 𝓝 (0:X) := by
    change U ∈ map j (𝓝 (0:X))
    rwa [hMap]
  obtain ⟨d,hd,hDiff⟩ := hC
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (inter_mem hJ hSigned)
  let a := min r d
  have ha : 0 < a := lt_min hr hd
  have hIn : ball (0:X) a ⊆ j ⁻¹' U ∩ {x | j x ∈ D ↔ 0 < ℓ x} :=
    (ball_subset_ball (min_le_left _ _)).trans hB
  let V := j '' ball (0:X) a
  have hV : V ∈ 𝓝 p := by
    rw [←hMap]
    change j ⁻¹' V ∈ 𝓝 (0:X)
    apply mem_of_superset (ball_mem_nhds 0 ha)
    intro x hx
    exact ⟨x,hx,rfl⟩
  have hExact : D ∩ V = j '' (ball (0:X) a ∩ {x | 0 < ℓ x}) := by
    ext x
    constructor
    · rintro ⟨hx,⟨y,hy,rfl⟩⟩
      exact ⟨y,⟨hy,(hIn hy).2.mp hx⟩,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(hIn hy.1).2.mpr hy.2,⟨y,hy.1,rfl⟩⟩
  have hConv : Convex ℝ {x : X | 0 < ℓ x} := by
    intro x hx y hy a b ha hb hab
    change 0 < ℓ x at hx
    change 0 < ℓ y at hy
    change 0 < ℓ (a • x+b • y)
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    by_cases h : 0 < a
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
    · have h' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos h' hy)
  refine ⟨V,hV,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (hIn hy).1
  · rw [hExact]
    exact ((convex_ball (0:X) a).inter hConv).isPreconnected.image j
      (hDiff.mono (fun _ hy => ball_subset_ball (min_le_right r d) hy.1))

end
end EMClassification
#print axioms EMClassification.other_end_actual_straightened_half_room_pays_connected_refinements
