import TOD4_GRAPH_ACTUAL_OUTER_NORMALIZED_SAME_LAPSE_R2

open Set Filter Function
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The genuine visible weak height on the positive side extends
continuously through the collapsed vertical at the original corner.
Outside this window choose the lower continuation. This artificial
choice does not enter the positive-side estimate or its cut reading. -/
theorem actualS1_same_local_visible_weak_height_extends_continuously_to_its_collapsed_corner
    {E : Type*} [TopologicalSpace E] (x₀ : E) (B : Set E) (Bo : IsOpen B)
    (lo hi : E→ℝ) (lc : ContinuousAt lo x₀) (hc : ContinuousAt hi x₀)
    (match0 : hi x₀=lo x₀)
    (cover : ∀ᶠ x in 𝓝 x₀,lo x<hi x→x∈B)
    (w : B→ℝ) (W : Continuous w)
    (ww : ∀ x : B,lo x.val≤w x ∧ w x≤hi x.val) :
    ∃ f : E→ℝ, (∀ x : B,f x.val=w x) ∧ f x₀=lo x₀ ∧ ContinuousAt f x₀ ∧
      (∀ᶠ x in 𝓝 x₀,lo x<hi x→ContinuousAt f x) := by
  classical
  let f := fun x=>if hx:x∈B then w ⟨x,hx⟩ else lo x
  have same (x : B) : f x.val=w x := dite_eq_left x.property
  have loF (x : E) : lo x≤f x := by
    by_cases h : x∈B
    · rw [same ⟨x,h⟩]
      exact (ww ⟨x,h⟩).1
    · simp [f,dite_eq_right h]
  have hiF (x : E) : f x≤max (lo x) (hi x) := by
    by_cases h : x∈B
    · rw [same ⟨x,h⟩]
      exact (ww ⟨x,h⟩).2.trans (le_max_right _ _)
    · simpa only [f,dite_eq_right h] using (le_max_left (lo x) (hi x))
  have f0 : f x₀=lo x₀ := le_antisymm ((hiF x₀).trans_eq (by rw [match0,max_self])) (loF x₀)
  have mc : ContinuousAt (fun x=>max (lo x) (hi x)) x₀ := lc.max hc
  have T : Tendsto f (𝓝 x₀) (𝓝 (lo x₀)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le lc.tendsto
      (by simpa only [match0,max_self] using mc.tendsto) loF hiF
  have fc : ContinuousOn f B := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact W.congr (fun x=>(same x).symm)
  have F0 : ContinuousAt f x₀ := by
    change Tendsto f (𝓝 x₀) (𝓝 (f x₀))
    rw [f0]
    exact T
  refine ⟨f,same,f0,F0,?_⟩
  filter_upwards [cover] with x X G
  exact fc.continuousAt (Bo.mem_nhds (X G))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_local_visible_weak_height_extends_continuously_to_its_collapsed_corner