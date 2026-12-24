import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_PHYSICAL_OPEN_R2

/-! A positive pressure on a genuinely compact chart core pays
a uniform open margin at the actual base height. This occurs
before varying the ADM parameter or applying the IFT. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Metric
open scoped Topology BoundedContinuousFunction
noncomputable section
variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]

theorem actualFilling_positive_Holder_on_same_compact_core_supplies_box
    (α : ℝ) (p : actualGraphHolderSubmodule X α) (P : ∀ x,0<p.val.1 x) :
    ∃ d M η : ℝ,0<d ∧ 0<η ∧
      ∀ x,d+η≤p.val.1 x ∧ p.val.1 x≤M-η := by
  obtain ⟨x,_,h⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty p.val.1.continuous.continuousOn
  let e := p.val.1 x/3
  have e₀ : 0<e := div_pos (P x) (by norm_num)
  refine ⟨e,‖p.val.1‖+e,e,e₀,e₀,?_⟩
  intro y
  have F : p.val.1 x≤p.val.1 y := h (Set.mem_univ y)
  have g := (le_abs_self (p.val.1 y)).trans (p.val.1.norm_coe_le_norm y)
  refine ⟨?_,by linarith only [g]⟩
  dsimp only [e]
  linarith only [F,P x]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_positive_Holder_on_same_compact_core_supplies_box
