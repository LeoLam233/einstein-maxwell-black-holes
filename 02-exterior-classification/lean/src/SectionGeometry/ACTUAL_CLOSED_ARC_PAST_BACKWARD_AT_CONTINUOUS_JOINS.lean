import TOD4_S1_ACTUAL_CLOSED_ARC_NO_REVERSE_SIDE_AT_CONTINUOUS_JOINS

open Set Filter Function
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The actual old past side is invariant under moving backwards
along the same physical parameter interval. This is the
continuous-endpoint counterpart to the original future-side lemma. -/
theorem actualS1_closed_arc_cannot_enter_original_past_open_side
    {M : Type*} [TopologicalSpace M] (P F C : Set M)
    (Po : IsOpen P) (Fo : IsOpen F) (PF : Disjoint P F) (all : P∪F∪C=univ)
    (e : ℝ→M) (a b : ℝ) (AB : a≤b) (ec : ContinuousOn e (Icc a b))
    (contact : ∀ t∈Icc a b,t<b→e t∈C→
      ∀ᶠ s in 𝓝[>] t,s∈Icc a b→e s∈F)
    (finish : e b∈P) :
    e a∈P := by
  classical
  by_contra A
  let I := Icc a b
  let x : I→M := fun t=>e t.val
  have xc : Continuous x := continuousOn_iff_continuous_domRestrict.mp ec
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let N := x ⁻¹' Pᶜ
  have Nc : IsCompact N := (Po.isClosed_compl.preimage xc).isCompact
  let a' : I := ⟨a,le_rfl,AB⟩
  have aN : a'∈N := A
  obtain ⟨c,cN,Cmax⟩ := Nc.exists_isMaxOn ⟨a',aN⟩ continuous_subtype_val.continuousOn
  have Cp : e c.val∉P := cN
  have qb : c.val<b := lt_of_le_of_ne c.property.2 (fun Z=>Cp (Z.symm ▸ finish))
  have CS : ∀ᶠ s in 𝓝[>] c.val,s∈I→e s∈F := by
    have T : e c.val∈P∪F∪C := by rw [all]; exact mem_univ _
    rcases T with (A|B)|G
    · exact (Cp A).elim
    · have B' : ∀ᶠ s in 𝓝 c.val,s∈I→e s∈F := by
        rw [←eventually_nhdsWithin_iff]
        exact (ec c.val c.property).tendsto.eventually (Fo.eventually_mem B)
      exact B'.filter_mono nhdsWithin_le_nhds
    · exact contact c.val c.property qb G
  have H : ∀ᶠ s in 𝓝 c.val,s<b := Iio_mem_nhds qb
  have H' : ∀ᶠ s in 𝓝[>] c.val,c.val<s := self_mem_nhdsWithin
  obtain ⟨s,F',sb,cs⟩ := (CS.and ((H.filter_mono nhdsWithin_le_nhds).and H')).exists
  have S' : s∈I := ⟨c.property.1.trans cs.le,sb.le⟩
  let S : I := ⟨s,S'⟩
  have SN : S∈N := fun P'=>Set.disjoint_left.mp PF P' (F' S')
  exact cs.not_ge (Cmax SN)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_closed_arc_cannot_enter_original_past_open_side