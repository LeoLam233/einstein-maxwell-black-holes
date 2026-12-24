import TOD4_S1_ACTUAL_TWO_OPEN_SIDES_NO_REVERSE_CROSS_R2

open Set Filter Function
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Forward invariance of the actual future side along a physical
arc whose endpoint is merely continuous, not differentiable.
The first exit is read on the same compact parameter interval. -/
theorem actualS1_closed_arc_cannot_leave_original_future_open_side
    {M : Type*} [TopologicalSpace M] (P F C : Set M)
    (Po : IsOpen P) (Fo : IsOpen F) (PF : Disjoint P F) (all : P∪F∪C=univ)
    (e : ℝ→M) (a b : ℝ) (AB : a≤b) (ec : ContinuousOn e (Icc a b))
    (contact : ∀ t∈Icc a b,a<t→e t∈C→
      ∀ᶠ s in 𝓝[<] t,s∈Icc a b→e s∈P)
    (start : e a∈F) :
    e b∈F := by
  classical
  by_contra B
  let I := Icc a b
  let x : I→M := fun t=>e t.val
  have xc : Continuous x := continuousOn_iff_continuous_domRestrict.mp ec
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let N := x ⁻¹' Fᶜ
  have Nc : IsCompact N := (Fo.isClosed_compl.preimage xc).isCompact
  let b' : I := ⟨b,AB,le_rfl⟩
  have bN : b'∈N := B
  obtain ⟨c,cN,Cmin⟩ := Nc.exists_isMinOn ⟨b',bN⟩ continuous_subtype_val.continuousOn
  have Cf : e c.val∉F := cN
  have qa : a<c.val := lt_of_le_of_ne c.property.1 (fun Z=>Cf (Z ▸ start))
  have CS : ∀ᶠ s in 𝓝[<] c.val,s∈I→e s∈P := by
    have T : e c.val∈P∪F∪C := by rw [all]; exact mem_univ _
    rcases T with (A|B)|G
    · have A' : ∀ᶠ s in 𝓝 c.val,s∈I→e s∈P := by
        rw [←eventually_nhdsWithin_iff]
        exact (ec c.val c.property).tendsto.eventually (Po.eventually_mem A)
      exact A'.filter_mono nhdsWithin_le_nhds
    · exact (Cf B).elim
    · exact contact c.val c.property qa G
  have H : ∀ᶠ s in 𝓝 c.val,a<s := Ioi_mem_nhds qa
  have H' : ∀ᶠ s in 𝓝[<] c.val,s<c.val := self_mem_nhdsWithin
  obtain ⟨s,P',as',sc⟩ := (CS.and ((H.filter_mono nhdsWithin_le_nhds).and H')).exists
  have S' : s∈I := ⟨as'.le,sc.le.trans c.property.2⟩
  let S : I := ⟨s,S'⟩
  have SN : S∈N := fun F'=>Set.disjoint_left.mp PF (P' S') F'
  exact sc.not_ge (Cmin SN)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_closed_arc_cannot_leave_original_future_open_side