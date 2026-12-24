import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_PROJECTION_SURJECTIVE_TWO_FIBER
import TOD6_HORIZON_ACTUAL_SEPARATED_EXTERIOR_SIDE_GERM_TOPOLOGY_R2
import TOD6_OTHER_END_ACTUAL_TWO_AXIS_ROOTS_TRUE_BOUNDARY_SIGNS
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M]

/-- A continuous physical boundary graph in one chosen real side
has a continuous lift into that same separated side, not just into
the ambient closure. The lift's range is in the original side germ. -/
theorem other_end_actual_same_side_section_lifts_written_root_graph
    {sheets : M → Set (Set M)} (V U : Set M)
    (hSheet : ∀ p ∈ closure V ∩ U, V ∈ sheets p)
    (Ω : Set LabelPlane) (g : LabelPlane → M) (hG : ContinuousOn g Ω)
    (hMaps : MapsTo g Ω (closure V ∩ U))
    (x : OriginalExteriorSideGerm sheets) (y₀ : LabelPlane) (hy₀ : y₀ ∈ Ω)
    (hBase : g y₀ = x.point) (hSide : x.germ = 𝓝[V] x.point) :
    ∃ L : LabelPlane → OriginalExteriorSideGerm sheets, ContinuousOn L Ω ∧ L y₀ = x ∧
      ∀ y ∈ Ω, (L y).point = g y ∧ V ∈ (L y).germ := by
  classical
  let J : Ω → ↥(closure V ∩ U) := fun y => ⟨g y,hMaps y.property⟩
  have hJ : Continuous J := (continuousOn_iff_continuous_domRestrict.mp hG).subtype_mk _
  let F := (OriginalExteriorSideGerm.sideSection V U hSheet) ∘ J
  have hF : Continuous F := (OriginalExteriorSideGerm.section_continuous V U hSheet).comp hJ
  let L := fun y : LabelPlane => if hy : y ∈ Ω then F ⟨y,hy⟩ else x
  have hLF (y : Ω) : L y.val = F y := dite_eq_left y.property
  have hLc : ContinuousOn L Ω := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun y : Ω => L y.val)
    rw [funext hLF]
    exact hF
  have hyEq : L y₀ = F ⟨y₀,hy₀⟩ := hLF ⟨y₀,hy₀⟩
  refine ⟨L,hLc,?_ ,?_⟩
  · rw [hyEq]
    apply original_exterior_side_germs_eq_on_point_and_filter
    · exact hBase
    · change 𝓝[V] (g y₀) = x.germ
      rw [hBase,hSide]
  · intro y hy
    rw [hLF ⟨y,hy⟩]
    exact ⟨rfl,self_mem_nhdsWithin⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_side_section_lifts_written_root_graph
