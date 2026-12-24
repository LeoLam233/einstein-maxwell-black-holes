import TOD4_TOD5_S1_ACTUAL_THE_GENUINE_PHYSICAL_TEMPORAL_PRODUCT_BUILDS_ITS_WEAK_HEIGHT_ON_THE_WHOLE_CLOSED_VISIBLE_SCREEN_R2

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- On any noncollapsed genuine vertical, the same continuous
weak height belongs either to the true old graph or to closure
of the correct one-sided stratum in this same native copy. A
labelled closure is then read by the first carrier, rather than
being reassigned from the ambient point. -/
theorem actualS1_real_positive_vertical_weak_height_pays_either_old_graph_or_its_true_one_sided_closure
    {X : Type*} [TopologicalSpace X]
    (P F C : Set X) (v : ℝ→X) (lo hi w : ℝ)
    (gap : lo<hi) (W : w∈Icc lo hi) (Cw : ContinuousAt v w)
    (old : ∀ t∈Ioo lo hi,(v t∈C↔w=t)∧(t<w→v t∈P)∧(w<t→v t∈F)) :
    v w∈C ∨ (w=hi∧v w∈closure P) ∨ (w=lo∧v w∈closure F) := by
  by_cases low : w=lo
  · refine Or.inr (Or.inr ⟨low,?_⟩)
    subst w
    apply mem_closure_iff_nhds.mpr
    intro U U₀
    have near : ∀ᶠ t in 𝓝[>] lo,v t∈U := (Cw.tendsto.eventually U₀).filter_mono nhdsWithin_le_nhds
    have small : ∀ᶠ t in 𝓝[>] lo,t<hi :=
      (show ∀ᶠ t in 𝓝 lo,t<hi from Iio_mem_nhds gap).filter_mono nhdsWithin_le_nhds
    have after : ∀ᶠ t in 𝓝[>] lo,lo<t := self_mem_nhdsWithin
    obtain ⟨t,O,H,L⟩ := (near.and (small.and after)).exists
    exact ⟨v t,O,(old t ⟨L,H⟩).2.2 L⟩
  by_cases high : w=hi
  · refine Or.inr (Or.inl ⟨high,?_⟩)
    subst w
    apply mem_closure_iff_nhds.mpr
    intro U U₀
    have near : ∀ᶠ t in 𝓝[<] hi,v t∈U := (Cw.tendsto.eventually U₀).filter_mono nhdsWithin_le_nhds
    have large : ∀ᶠ t in 𝓝[<] hi,lo<t :=
      (show ∀ᶠ t in 𝓝 hi,lo<t from Ioi_mem_nhds gap).filter_mono nhdsWithin_le_nhds
    have before : ∀ᶠ t in 𝓝[<] hi,t<hi := self_mem_nhdsWithin
    obtain ⟨t,O,L,H⟩ := (near.and (large.and before)).exists
    exact ⟨v t,O,(old t ⟨L,H⟩).2.1 H⟩
  exact Or.inl ((old w ⟨lt_of_le_of_ne W.1 (Ne.symm low),lt_of_le_of_ne W.2 high⟩).1.mpr rfl)

/-- After the same retained old point fixes the center height,
continuity steers the graph strictly away from any artificial
lower or upper time cap. Such a cap can never be mistaken for an
actual horizon contact. -/
theorem actualS1_near_the_same_retained_height_the_true_weak_graph_never_touches_an_artificial_time_cap
    {Y : Type*} [TopologicalSpace Y] (y : Y) (w : Y→ℝ) (a r : ℝ)
    (W : ContinuousAt w y) (center : w y=a) (r₀ : 0<r) :
    ∀ᶠ z in 𝓝 y,w z∈Ioo (a-r) (a+r) := by
  have T : a∈Ioo (a-r) (a+r) := ⟨by linarith only [r₀],by linarith only [r₀]⟩
  apply W.tendsto.eventually
  rw [center]
  exact isOpen_Ioo.mem_nhds T

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_real_positive_vertical_weak_height_pays_either_old_graph_or_its_true_one_sided_closure
#print axioms EMClassification.Tod4.actualS1_near_the_same_retained_height_the_true_weak_graph_never_touches_an_artificial_time_cap

