import TOD6_HORIZON_ACTUAL_SEPARATED_CLOSED_EXACT_CHART_HOMEOMORPH_R2
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem original_actual_persistent_branch_chart_on_closed_model
    (E U V W : Set X) (hU : IsOpen U)
    (he : ∀ p ∈ U, ∃ B : OriginalLocalExteriorBranchPair E p, B.pos = V ∧ B.neg = W)
    (a : OpenPartialHomeomorph X Y) (Q : Set Y) (hUS : U ⊆ a.source)
    (hRead : ∀ q ∈ U, q ∈ closure V ↔ a q ∈ Q) :
    Nonempty (((OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels E) U V :
        Set (OriginalExteriorSideGerm (originalExteriorSideLabels E)))) ≃ₜ
      ↥((a.restrOpen U hU).target ∩ Q)) := by
  let A := a.restrOpen U hU
  have hS : A.source = U := inter_eq_right.mpr hUS
  obtain ⟨L⟩ := original_actual_persistent_branch_label_lifts_closed_window E U V W he
  have hs : closure V ∩ U ⊆ A.source := hS.symm ▸ inter_subset_right
  have h : ∀ q ∈ A.source, q ∈ closure V ∩ U ↔ A q ∈ Q := by
    intro q hq
    have hqU : q ∈ U := hS ▸ hq
    rw [show A q = a q by exact congrFun (OpenPartialHomeomorph.coe_restrOpen a hU) q]
    exact ⟨fun hh => (hRead q hqU).mp hh.1,fun hh => ⟨(hRead q hqU).mpr hh,hqU⟩⟩
  exact ⟨L.symm.trans (originalActualClosedSetChartHomeomorph A _ Q hs h)⟩

end
end EMClassification
#print axioms EMClassification.original_actual_persistent_branch_chart_on_closed_model