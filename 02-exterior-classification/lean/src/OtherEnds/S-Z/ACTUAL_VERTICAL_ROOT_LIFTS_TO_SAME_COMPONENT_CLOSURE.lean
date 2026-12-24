import TOD6_OTHER_END_ACTUAL_SAME_SIDE_SECTION_LIFTS_ROOT_GRAPH_R3
import Mathlib.Topology.Order.Compact
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M]

/-- Taking an actual vertical root as a limit of points in the same
positive side keeps the boundary point in the closure of the original
labeled cut component, not just in an ambient projected closure. -/
theorem other_end_actual_vertical_root_keeps_same_labeled_closure
    {sheets : M → Set (Set M)} (V U D : Set M)
    (hSheet : ∀ p ∈ closure V ∩ U, V ∈ sheets p)
    (a b : ℝ) (hab : a < b) (g : ℝ → M) (hG : ContinuousOn g (Icc a b))
    (hMaps : MapsTo g (Icc a b) (closure V ∩ U))
    (hSide : MapsTo g (Ioo a b) D)
    (x : OriginalExteriorSideGerm sheets) (hBase : g a = x.point) (hGerm : x.germ = 𝓝[V] x.point) :
    x ∈ closure {l : OriginalExteriorSideGerm sheets | l.point ∈ D} := by
  classical
  let J : ↥(Icc a b) → ↥(closure V ∩ U) := fun y => ⟨g y,hMaps y.property⟩
  have hJ : Continuous J := (continuousOn_iff_continuous_domRestrict.mp hG).subtype_mk _
  let F := (OriginalExteriorSideGerm.sideSection V U hSheet) ∘ J
  have hF : Continuous F := (OriginalExteriorSideGerm.section_continuous V U hSheet).comp hJ
  let L := fun y : ℝ => if hy : y ∈ Icc a b then F ⟨y,hy⟩ else x
  have hLF (y : ↥(Icc a b)) : L y.val = F y := dite_eq_left y.property
  have hLc : ContinuousOn L (Icc a b) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun y : ↥(Icc a b) => L y.val)
    rw [funext hLF]
    exact hF
  have ha : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hLa : L a = x := by
    rw [hLF ⟨a,ha⟩]
    apply original_exterior_side_germs_eq_on_point_and_filter
    · exact hBase
    · change 𝓝[V] (g a) = x.germ
      rw [hBase,hGerm]
  have _ : NeBot (𝓝[Ioo a b] a) := by
    rw [←mem_closure_iff_nhdsWithin_neBot,closure_Ioo hab.ne]
    exact ha
  have hLim : Tendsto L (𝓝[Ioo a b] a) (𝓝 x) :=
    hLa ▸ (hLc a ha).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  refine isClosed_closure.mem_of_tendsto hLim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply subset_closure
  change (L t).point ∈ D
  rw [hLF ⟨t,Ioo_subset_Icc_self ht⟩]
  exact hSide ht

end
end EMClassification
#print axioms EMClassification.other_end_actual_vertical_root_keeps_same_labeled_closure
