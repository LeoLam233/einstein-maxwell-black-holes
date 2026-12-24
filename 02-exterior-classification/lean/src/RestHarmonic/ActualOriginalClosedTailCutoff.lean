import integration_tod3.RestActualOriginalClosedOrbitTails
import integration_tod3.RestActualKomarSectionRebase
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth cutoff on the *actual* old orbit end. Its active
closure is a proved closed physical tail, so extending by zero
introduces no fictitious seam near the core. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace SpaceModel Y]

def restMassActualClosedTailCutoff (O : Set Y) (ρ : Y→ℝ)
    (a b : ℝ) (q : Y) : ℝ := by
  classical
  exact if q∈O then Real.smoothTransition ((ρ q-a)/(b-a)) else 0

omit [TopologicalSpace Y] [ChartedSpace SpaceModel Y] in
theorem rest_mass_actual_closed_tail_cutoff_zero_off_active
    (O : Set Y) (ρ : Y→ℝ) (a b : ℝ) (ab : a<b) (q : Y)
    (h : q∉{x|x∈O ∧ a≤ρ x}) :
    restMassActualClosedTailCutoff O ρ a b q=0 := by
  classical
  unfold restMassActualClosedTailCutoff
  by_cases W : q∈O
  · rw [ite_eq_left W]
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge (fun A=>h ⟨W,A⟩))) (sub_nonneg.mpr ab.le)
  · exact ite_eq_right W

theorem rest_mass_actual_closed_tail_cutoff_smooth
    (O : Set Y) (openO : IsOpen O) (ρ : Y→ℝ) (ρC : ContMDiffOn CutModel RModel ∞ ρ O)
    (a b : ℝ) (ab : a<b) (closed : IsClosed {x|x∈O ∧ a≤ρ x}) :
    ContMDiff CutModel RModel ∞ (restMassActualClosedTailCutoff O ρ a b) ∧
    ∀ x∉O,restMassActualClosedTailCutoff O ρ a b=ᶠ[𝓝 x](fun _=>0) := by
  classical
  let L := {x|x∈O ∧ a≤ρ x}
  have off (x : Y) (hx : x∉O) :
      restMassActualClosedTailCutoff O ρ a b=ᶠ[𝓝 x](fun _=>0) := by
    have en : ∀ᶠ y in 𝓝 x,y∉L := closed.isOpen_compl.eventually_mem (show x∈Lᶜ from fun h=>hx h.1)
    exact en.mono (fun y hy=>rest_mass_actual_closed_tail_cutoff_zero_off_active O ρ a b ab y hy)
  refine ⟨?_,off⟩
  intro x
  by_cases hx : x∈O
  · have fs : ContMDiffAt CutModel RModel ∞ (fun z=>(ρ z-a)/(b-a)) x :=
      ((ρC x hx).contMDiffAt (openO.mem_nhds hx)).sub contMDiffAt_const |>.div_const _
    have gs : ContMDiffAt RModel RModel ∞ Real.smoothTransition ( (ρ x-a)/(b-a)) :=
      (Real.smoothTransition.contDiff.contDiffAt).contMDiffAt
    have G : ContMDiffAt CutModel RModel ∞ (Real.smoothTransition ∘ fun y=>(ρ y-a)/(b-a)) x := gs.comp x fs
    have eq : restMassActualClosedTailCutoff O ρ a b=ᶠ[𝓝 x]
        (Real.smoothTransition ∘ fun y=>(ρ y-a)/(b-a)) :=
      (openO.eventually_mem hx).mono (fun y hy=>by
        unfold restMassActualClosedTailCutoff
        rw [ite_eq_left hy,Function.comp_apply])
    exact G.congr_of_eventuallyEq eq
  · exact contMDiffAt_const.congr_of_eventuallyEq (off x hx)

omit [TopologicalSpace Y] [ChartedSpace SpaceModel Y] in
theorem rest_mass_actual_closed_tail_cutoff_one_on_deeper_real_tail
    (O : Set Y) (ρ : Y→ℝ) (a b : ℝ) (ab : a<b) (q : Y) (qO : q∈O) (deep : b≤ρ q) :
    restMassActualClosedTailCutoff O ρ a b q=1 := by
  classical
  unfold restMassActualClosedTailCutoff
  rw [ite_eq_left qO]
  apply Real.smoothTransition.one_of_one_le
  exact (le_div_iff₀ (sub_pos.mpr ab)).mpr (by linarith)

#print axioms rest_mass_actual_closed_tail_cutoff_zero_off_active
#print axioms rest_mass_actual_closed_tail_cutoff_smooth
#print axioms rest_mass_actual_closed_tail_cutoff_one_on_deeper_real_tail
end
end EMClassification.Tod3.RestHarmonic
