import integration_tod3.SpinActualWeakConnectionIteration
import TOD4_SCHAUDER_ACTUAL_HESSIAN_FULL_TRACE_L2_R2

/-! Exact weak Hessian of the original C30R cutoff W=ηu. It
contains all three product terms with the original coordinates
and no assumed classical second derivative of u. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphWeakCutValue (η u : SpaceModel→ℝ) : SpaceModel→ℝ :=
  fun y=>η y*u y

def actualGraphWeakCutGradient (η u : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ)
    (j : Ix3) : SpaceModel→ℝ :=
  fun y=>η y*v j y+chartDirectional (endUnitAxis j) η y*u y

def actualGraphWeakCutHessian (η u : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ)
    (w : Ix3→Ix3→SpaceModel→ℝ) (i j : Ix3) : SpaceModel→ℝ :=
  fun y=>η y*w i j y+chartDirectional (endUnitAxis i) η y*v j y+
    (chartDirectional (endUnitAxis j) η y*v i y+
      chartDirectional (endUnitAxis i) (chartDirectional (endUnitAxis j) η) y*u y)

theorem actualGraph_exact_cutoff_weak_jets
    (Ω : Opens SpaceModel) (η u : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ)
    (w : Ix3→Ix3→SpaceModel→ℝ) (hη : SmoothLocalTest Ω η)
    (ui : LocallyIntegrableOn u Ω volume) (vi : ∀ j,LocallyIntegrableOn (v j) Ω volume)
    (wi : ∀ i j,LocallyIntegrableOn (w i j) Ω volume)
    (du : ∀ j,TestedWeakDerivative volume Ω (endUnitAxis j) u (v j))
    (dv : ∀ i j,TestedWeakDerivative volume Ω (endUnitAxis i) (v j) (w i j)) :
    Integrable (actualGraphWeakCutValue η u) volume ∧
    (∀ j,Integrable (actualGraphWeakCutGradient η u v j) volume ∧
      TestedWeakDerivative volume ⊤ (endUnitAxis j) (actualGraphWeakCutValue η u)
        (actualGraphWeakCutGradient η u v j)) ∧
    ∀ i j,Integrable (actualGraphWeakCutHessian η u v w i j) volume ∧
      TestedWeakDerivative volume ⊤ (endUnitAxis i) (actualGraphWeakCutGradient η u v j)
        (actualGraphWeakCutHessian η u v w i j) := by
  refine ⟨hη.integrable_mul ui,fun j=>(tested_localized_weakDerivative (endUnitAxis j)
    ui (vi j) hη (du j)).2,?_⟩
  intro i j
  have A := tested_localized_weakDerivative (endUnitAxis i) (vi j) (wi i j) hη (dv i j)
  have B := tested_localized_weakDerivative (endUnitAxis i) ui (vi i)
    (hη.directional (endUnitAxis j)) (du i)
  refine ⟨A.2.1.add B.2.1,?_⟩
  exact tested_global_add A.1 B.1 A.2.1 B.2.1 A.2.2 B.2.2

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_exact_cutoff_weak_jets
