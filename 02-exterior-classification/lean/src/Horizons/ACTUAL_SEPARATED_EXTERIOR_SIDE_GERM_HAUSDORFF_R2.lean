import TOD6_HORIZON_ACTUAL_SEPARATED_EXTERIOR_SIDE_GERM_TOPOLOGY_R2
import Mathlib.Topology.Separation.Hausdorff

open Set Filter Function
open scoped Topology
namespace EMClassification.OriginalExteriorSideGerm
noncomputable section
variable {M : Type*} [TopologicalSpace M] [T2Space M] {sheets : M → Set (Set M)}

/-- Opposite actual side interiors are disjoint, so their germs
separate even when the physical base point agrees. Distinct base
points are separated by the original physical ambient topology. -/
theorem t2_from_disjoint_same_base_sides
    (hSep : ∀ x y : OriginalExteriorSideGerm sheets, x ≠ y → x.point = y.point →
      ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ U ∈ x.germ ∧ V ∈ y.germ ∧ Disjoint U V) :
    T2Space (OriginalExteriorSideGerm sheets) := by
  constructor
  intro x y hNe
  by_cases hBase : x.point = y.point
  · obtain ⟨U,V,hU,hV,hUx,hVy,hDis⟩ := hSep x y hNe hBase
    refine ⟨germOpen U,germOpen V,isOpen_germ U hU,isOpen_germ V hV,hUx,hVy,?_⟩
    refine disjoint_left.mpr ?_
    intro p hp hq
    have : NeBot p.germ := germ_neBot p
    have hm : U∩V ∈ p.germ := inter_mem hp hq
    rw [disjoint_iff_inter_eq_empty.mp hDis] at hm
    exact Filter.empty_notMem p.germ hm
  · obtain ⟨U,V,hU,hV,hUx,hVy,hDis⟩ := t2_separation hBase
    refine ⟨baseOpen U,baseOpen V,isOpen_base U hU,isOpen_base V hV,hUx,hVy,?_⟩
    exact disjoint_left.mpr (fun p hp hq => disjoint_left.mp hDis hp hq)

end
end EMClassification.OriginalExteriorSideGerm
#print axioms EMClassification.OriginalExteriorSideGerm.t2_from_disjoint_same_base_sides
