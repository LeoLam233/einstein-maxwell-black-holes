import TOD6_HORIZON_ONE_SIDED_ACTUAL_TAIL_INVARIANCE

open Set Filter Function
open scoped Topology
namespace EMClassification

/-- A limiting phase in one actual chart remains a tail limit under
the chart's own short flow germ. Neither an extension of that chart
flow nor global continuity away from the limiting phase is needed. -/
theorem horizon_one_sided_tail_local_shift
    {Y : Type*} [TopologicalSpace Y] (c : ℝ → Y) (P : Y → Y)
    (U : Set Y) {y : Y} (hU : U ∈ 𝓝 y) (hP : ContinuousWithinAt P U y)
    (s a₀ : ℝ) (hShift : ∀ t ≥ a₀, c t ∈ U → P (c t) = c (t+s))
    (hy : y ∈ ⋂ a : ℝ, closure (c '' Ici a)) :
    P y ∈ ⋂ a : ℝ, closure (c '' Ici a) := by
  apply mem_iInter.mpr
  intro a
  rw [mem_closure_iff_nhds]
  intro W hW
  have hInv : P ⁻¹' W ∈ 𝓝 y := by
    exact (hP.continuousAt hU).preimage_mem_nhds hW
  have hBoth := inter_mem hU hInv
  have hy' := mem_iInter.mp hy (max a₀ (a-s))
  obtain ⟨z,hz,hz'⟩ := (mem_closure_iff_nhds.mp hy') (U ∩ (P ⁻¹' W)) hBoth
  obtain ⟨t,ht,rfl⟩ := hz'
  have hlt : a ≤ t+s := sub_le_iff_le_add.mp ((le_max_right _ _).trans (mem_Ici.mp ht))
  refine ⟨P (c t),hz.2,?_⟩
  rw [hShift t ((le_max_left _ _).trans (mem_Ici.mp ht)) hz.1]
  exact ⟨t+s,mem_Ici.mpr hlt,rfl⟩

end EMClassification
#print axioms EMClassification.horizon_one_sided_tail_local_shift
