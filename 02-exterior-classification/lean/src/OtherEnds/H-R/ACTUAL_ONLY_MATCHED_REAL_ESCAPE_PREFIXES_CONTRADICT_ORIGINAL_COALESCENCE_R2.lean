import TOD6_OTHER_END_ACTUAL_ESCAPE_LOG_GAP_BUDGET_R2
import TOD6_OTHER_END_ACTUAL_ORIGINAL_COMPONENT_CORNER_STATE_EXISTS
open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1750000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Each finite prefix carries its own actual endpoint in the original
component and its actual gap there. No unrelated scalar profiles occur. -/
theorem other_end_actual_matched_physical_corner_prefixes_contradict_uniform_coalescence
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) (x₀ : H.outside) (s : ℝ)
    (R α C d₀ : ℝ) (hR : 0 < R) (hα : 0 < α) (hC : 0 ≤ C)
    (hClose : ∀ ε > 0, ∃ r : ℝ,
      ∀ c : OtherEndOriginalComponentCornerState (H.arbitraryOriginalKIDEnd E) x₀ s, r<‖c.x‖ →
        H.g (E.ι c.x) (mfderiv CutModel STModel E.ι c.x (c.v-c.w))
          (mfderiv CutModel STModel E.ι c.x (c.v-c.w)) < ε^2)
    (hPrefixes : ∀ T : ℝ, ∃ S > T,
      ∃ c : OtherEndOriginalComponentCornerState (H.arbitraryOriginalKIDEnd E) x₀ s,
      ∃ d : ℝ → ℝ, R^2+S^2/2 ≤ ‖c.x‖^2 ∧ d 0=d₀ ∧
        d S ^ 2 = H.g (E.ι c.x) (mfderiv CutModel STModel E.ι c.x (c.v-c.w))
          (mfderiv CutModel STModel E.ι c.x (c.v-c.w)) ∧
        (∀ t ∈ Icc 0 S, 0 < d t) ∧
        (∀ t ∈ Icc 0 S, ∃ D, HasDerivAt (fun z => Real.log (d z)) D t ∧
          |D| ≤ C*(R^2+t^2/2)^(-(1+α)/2))) : False := by
  let B := (C*2^(1+α))*(R^(-α)/α)
  let δ := Real.exp (Real.log d₀-B)
  have hδ : 0 < δ := Real.exp_pos _
  obtain ⟨r,hr⟩ := hClose δ hδ
  obtain ⟨S,hS,c,d,hRad,h0,hLast,hPos,hRate⟩ := hPrefixes (2*(max r 0+1))
  have hMr : 0 ≤ max r 0 := le_max_right _ _
  have hS' : 0 ≤ S := by linarith only [hS,hMr]
  have hHalf : S/2 ≤ ‖c.x‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg c.x)).mp
    nlinarith only [hRad,sq_nonneg R,sq_nonneg S]
  have hFar : r < ‖c.x‖ := by linarith only [hS,hHalf,le_max_left r 0]
  have hp := hPos S ⟨hS',le_rfl⟩
  have hSmall : d S < δ := (sq_lt_sq₀ hp.le hδ.le).mp (hLast.trans_lt (hr c hFar))
  have hBudget := other_end_actual_escape_log_gap_uniform_budget R α C S hR hα hC hS'
    (fun z => Real.log (d z)) hRate
  rw [h0] at hBudget
  have hLow : Real.log d₀-B ≤ Real.log (d S) := by linarith only [(abs_le.mp hBudget).1]
  have hExp := Real.exp_le_exp.mpr hLow
  rw [Real.exp_log hp] at hExp
  exact (not_lt_of_ge hExp) hSmall

end
end EMClassification
#print axioms EMClassification.other_end_actual_matched_physical_corner_prefixes_contradict_uniform_coalescence
