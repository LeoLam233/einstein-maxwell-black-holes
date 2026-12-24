import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Normed.Module.Basic

open Set Filter Metric
open scoped Topology
namespace EMClassification
/-- Compact frames (including the compact radius interval) make the
    projection of the closed set of bad tube coordinates closed. -/
theorem horizonGenerator_uniform_annulus_exclusion
    {E B : Type*} [NormedAddCommGroup E] [TopologicalSpace B]
    [CompactSpace B] (Z : Set (E × B)) (hZ : IsClosed Z)
    (hzero : ∀ b : B, ((0 : E), b) ∉ Z) :
    ∃ ε > 0, ∀ x : E, ‖x‖ < ε → ∀ b : B, (x,b) ∉ Z := by
  have hClosed : IsClosed (Prod.fst '' Z) := isClosedMap_fst_of_compactSpace Z hZ
  have h0 : (0:E) ∈ (Prod.fst '' Z)ᶜ := by
    rintro ⟨⟨x,b⟩, hz, hx⟩
    change x = 0 at hx
    subst x
    exact hzero b hz
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hClosed.isOpen_compl.mem_nhds h0)
  refine ⟨ε,hε,?_⟩
  intro x hx b hb
  have hball : x ∈ ball (0:E) ε := by simpa [Metric.mem_ball, dist_zero_right] using hx
  exact hsub hball ⟨(x,b),hb,rfl⟩
end EMClassification
#print axioms EMClassification.horizonGenerator_uniform_annulus_exclusion