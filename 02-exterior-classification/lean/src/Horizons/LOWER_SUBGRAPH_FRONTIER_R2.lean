import TOD6_HORIZON_GRAPH_FLATTEN_SMOOTH
import Mathlib.Topology.Order.DenselyOrdered

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

theorem horizon_lower_subgraph_frontier (b : SpaceModel → ℝ) (hb : Continuous b) :
    frontier {p : ℝ × SpaceModel | p.1 < b p.2} =
      {p : ℝ × SpaceModel | p.1 = b p.2} := by
  let E := horizon_graph_flatten b hb
  have hS : {q : ℝ × SpaceModel | q.1 < 0} = Iio (0:ℝ) ×ˢ (univ : Set SpaceModel) := by
    ext q
    simp
  have hF : frontier (Iio (0:ℝ) ×ˢ (univ : Set SpaceModel)) =
      ({0} : Set ℝ) ×ˢ (univ : Set SpaceModel) := by
    rw [frontier,closure_prod_eq,interior_prod_eq,closure_Iio,closure_univ,interior_univ,
      isOpen_Iio.interior_eq]
    ext q
    simp [le_antisymm_iff]
  rw [← horizon_graph_flatten_lower b hb,hS,← E.preimage_frontier,hF]
  ext p
  change ((p.1-b p.2) ∈ ({0} : Set ℝ) ∧ p.2 ∈ (univ : Set SpaceModel)) ↔ p.1 = b p.2
  simp [sub_eq_zero]

end
end EMClassification
#print axioms EMClassification.horizon_lower_subgraph_frontier
