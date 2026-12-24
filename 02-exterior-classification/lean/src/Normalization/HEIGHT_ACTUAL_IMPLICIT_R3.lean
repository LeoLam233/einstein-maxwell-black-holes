import TOD2_NORM_HEIGHT_RESIDUAL_C2_R5
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! The actual lifted scalar path is locally a differentiable graph.
The inverse is controlled by the time-integrated vertical slope of
the same full Volterra equation, including at planar x=0. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 4700000
local notation "X" => (ℝ×ℝ)

theorem height_actual_implicit_around_path
    (F : HeightPhase→ℝ) (hF : ContDiff ℝ (1+1) F) (p : HeightParameters)
    (zero : heightResidual F hF.continuous p=0)
    (small : timeIntegralBudget (heightVerticalSlope F
      ((contDiff_succ_iff_fderiv.mp hF).2.2).continuous p)<1) :
    ∃Y:X→HeightPath,Y p.1=p.2 ∧ ContDiffAt ℝ (1+1) Y p.1 ∧
      (∀ᶠ x in 𝓝 p.1,heightResidual F hF.continuous (x,Y x)=0) ∧
      (∀ᶠ q in 𝓝 p,heightResidual F hF.continuous q=0 ↔ Y q.1=q.2) := by
  let a := heightVerticalSlope F ((contDiff_succ_iff_fderiv.mp hF).2.2).continuous p
  let H := heightResidual F hF.continuous
  have reg : ContDiffAt ℝ (1+1) H p := (heightResidual_contDiff_two F hF).contDiffAt
  have E : (fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ X HeightPath)=
      ContinuousLinearMap.id ℝ HeightPath-heightVolterra a :=
    heightResidual_true_vertical_derivative F hF p
  have I : ((fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ X HeightPath)).IsInvertible := by
    rw [E]
    refine ⟨heightVolterraJacobianInverse a small,?_⟩
    apply ContinuousLinearMap.ext
    intro v
    exact heightVolterraJacobian_exact a small v
  let Y := reg.implicitFunction (by decide) I
  refine ⟨Y,reg.implicitFunction_apply_self _ _,reg.contDiffAt_implicitFunction _ _,?_,?_⟩
  · have h : ∀ᶠ x in 𝓝 p.1,H (x,Y x)=H p :=
      reg.eventually_apply_implicitFunction (by decide) I
    have Z : H p=0 := zero
    rw [Z] at h
    exact h
  · have h : ∀ᶠ q in 𝓝 p,H q=H p ↔ Y q.1=q.2 :=
      reg.eventually_apply_eq_iff_implicitFunction (by decide) I
    have Z : H p=0 := zero
    rw [Z] at h
    exact h

theorem height_selected_graph_receives_same_implicit
    (F : HeightPhase→ℝ) (hF : ContDiff ℝ (1+1) F) (p : HeightParameters)
    (zero : heightResidual F hF.continuous p=0)
    (small : timeIntegralBudget (heightVerticalSlope F
      ((contDiff_succ_iff_fderiv.mp hF).2.2).continuous p)<1)
    (chosen : X→HeightPath) (cont : ContinuousAt chosen p.1) (base : chosen p.1=p.2)
    (root : ∀ᶠ x in 𝓝 p.1,heightResidual F hF.continuous (x,chosen x)=0) :
    ContDiffAt ℝ (1+1) chosen p.1 := by
  obtain ⟨Y,_,reg,_,e⟩ := height_actual_implicit_around_path F hF p zero small
  have T : ContinuousAt (fun x=>(x,chosen x)) p.1 := continuous_id.continuousAt.prodMk cont
  have t : (fun x=>(x,chosen x)) p.1=p := by simp only [base,Prod.eta]
  have s := T.eventually (t.symm ▸ e)
  exact reg.congr_of_eventuallyEq (by
    filter_upwards [s,root] with x h hx
    exact (h.mp hx).symm)

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.height_actual_implicit_around_path
#print axioms EMClassification.RadialLiftIVP.height_selected_graph_receives_same_implicit

