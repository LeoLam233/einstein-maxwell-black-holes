import TOD6_HORIZON_ACTUAL_FIXED_CONE_BOUNDARY_GRAPH

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- The points relevant to the original corner really are approached
by positive gap fibers. This is proved from ambient exterior closure,
not by assuming the two Lipschitz graphs bound a nonempty local side. -/
theorem horizon_actual_corner_gap_accumulates_at_origin
    {M : Type*} [TopologicalSpace M]
    (Φ : ℝ × SpaceModel → M) (D : Set M)
    (bPlus bMinus : SpaceModel → ℝ) (B : Set (ℝ × SpaceModel))
    (hBo : IsOpen B) (hB : (0:ℝ × SpaceModel) ∈ B)
    (hΦ : ∀ U ⊆ B, IsOpen U → IsOpen (Φ '' U))
    (hRead : ∀ y ∈ B, Φ y ∈ D ↔ bMinus y.2 < y.1 ∧ y.1 < bPlus y.2)
    (hcl : Φ 0 ∈ closure D) :
    (0 : SpaceModel) ∈ closure {x | 0 < bPlus x - bMinus x} := by
  apply mem_closure_iff_nhds.mpr
  intro V hV
  obtain ⟨U,hUV,hUo,h0U⟩ := _root_.mem_nhds_iff.mp hV
  let W := B ∩ Prod.snd ⁻¹' U
  have hWo : IsOpen W := hBo.inter (hUo.preimage continuous_snd)
  have hW₀ : (0:ℝ × SpaceModel) ∈ W := ⟨hB,h0U⟩
  have hΦWo : IsOpen (Φ '' W) := hΦ W inter_subset_left hWo
  obtain ⟨_,⟨y,hy,rfl⟩,hDy⟩ := mem_closure_iff_nhds.mp hcl (Φ '' W)
    (hΦWo.mem_nhds ⟨0,hW₀,rfl⟩)
  obtain ⟨hLo,hHi⟩ := (hRead y hy.1).mp hDy
  exact ⟨y.2,hUV hy.2,sub_pos.mpr (hLo.trans hHi)⟩

end
end EMClassification
#print axioms EMClassification.horizon_actual_corner_gap_accumulates_at_origin
