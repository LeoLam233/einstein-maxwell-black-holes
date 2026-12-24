import Mathlib.Analysis.Calculus.ContDiff.Defs
open Set Filter
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem other_end_actual_C2_germ_has_open_C2_window
    (f : X → Y) (x : X) (h : ContDiffAt ℝ (1+1) f x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ (1+1) f U := by
  have h' : ContDiffWithinAt ℝ (1+1) f univ x := h.contDiffWithinAt
  obtain ⟨V,hV,hF⟩ := (contDiffWithinAt_iff_contDiffOn_nhds
    (f:=f) (s:=univ) (x:=x) (by simp : (1+1 : WithTop ENat) ≠ ∞)).mp h'
  have hV' : V ∈ 𝓝 x := by simpa using hV
  obtain ⟨U,hU,hO,hx⟩ := mem_nhds_iff.mp hV'
  exact ⟨U,hO,hx,hF.mono hU⟩

theorem other_end_actual_C2_germ_has_eventually_differentiable_readback
    (f : X → Y) (x : X) (h : ContDiffAt ℝ (1+1) f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  obtain ⟨U,hO,hx,hU⟩ := other_end_actual_C2_germ_has_open_C2_window f x h
  exact (hO.eventually_mem hx).mono fun y hy =>
    (hU.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)

end
end EMClassification
#print axioms EMClassification.other_end_actual_C2_germ_has_open_C2_window
#print axioms EMClassification.other_end_actual_C2_germ_has_eventually_differentiable_readback

