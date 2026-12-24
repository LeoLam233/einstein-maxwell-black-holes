import Mathlib.Analysis.Calculus.Deriv.Comp
import TOD6_OTHER_END_ACTUAL_LIP_LEFT_COORDINATE_TANGENT_GERM
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- If the actual stationary short orbit stays in the same local physical
lip image, the true Killing vector is tangent there. Its lifted phase
coordinate is obtained by differentiating the fixed left coordinate. -/
theorem other_end_actual_stationary_written_orbit_in_same_lip_pays_true_tangent
    (j : Y → X) (P : X →L[ℝ] Y) (b : X) (y : Y)
    (γ : ℝ → X) (t : ℝ) (T : X)
    (hγ : HasDerivAt γ T t) (hJ : DifferentiableAt ℝ j y)
    (h0 : γ t = j y) (hRead : P (j y-b) = y)
    (hLip : ∀ᶠ s in 𝓝 t, γ s = j (P (γ s-b))) :
    T ∈ (fderiv ℝ j y).range := by
  let u := fun s => P (γ s-b)
  have hu : u t = y := by rw [show u t = P (γ t-b) from rfl,h0,hRead]
  have hU : HasDerivAt u (P T) t := P.hasFDerivAt.comp_hasDerivAt t (hγ.sub_const b)
  have hJ' : HasFDerivAt j (fderiv ℝ j y) (u t) := hu.symm ▸ hJ.hasFDerivAt
  have hT := (hJ'.comp_hasDerivAt t hU).congr_of_eventuallyEq hLip
  exact ⟨P T,hT.unique hγ⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_stationary_written_orbit_in_same_lip_pays_true_tangent
