import TOD6_OTHER_END_ACTUAL_SWEEP_HEIGHT_SAME_NULL_JETS_R2
import Mathlib.LinearAlgebra.Dual.Lemmas
open Set Filter Function
namespace EMClassification
noncomputable section
variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup V] [Module ℝ V]

/-- The induced form of the original spacelike sweep provides its
own tangential projection by a finite-dimensional Riesz map. -/
theorem other_end_actual_spacelike_sweep_tangent_projection
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] V)
    (hP : ∀ u ≠ 0, 0 < B (D u) (D u)) (T : V) :
    ∃ u : E, ∀ w, B T (D w) = B (D u) (D w) := by
  let G : E →ₗ[ℝ] Module.Dual ℝ E := {
    toFun := fun u => (B (D u)).comp D
    map_add' := by
      intro x y
      ext w
      simp [map_add,LinearMap.add_apply]
    map_smul' := by
      intro x y
      apply LinearMap.ext
      intro w
      simp only [LinearMap.comp_apply,map_smul,LinearMap.smul_apply,RingHom.id_apply] }
  have hGi : Injective G := by
    intro u v he
    by_contra hn
    have hp := hP (u-v) (sub_ne_zero.mpr hn)
    have hGz : G (u-v) = 0 := by rw [map_sub,he,sub_self]
    have hAt := congrArg (fun F : Module.Dual ℝ E => F (u-v)) hGz
    change B (D (u-v)) (D (u-v)) = 0 at hAt
    exact hp.ne' hAt
  let b := Module.finBasis ℝ E
  have hDim : Module.finrank ℝ E = Module.finrank ℝ (Module.Dual ℝ E) :=
    (Module.finrank_eq_card_basis b).trans (Module.finrank_eq_card_basis b.dualBasis).symm
  let A : E ≃ₗ[ℝ] Module.Dual ℝ E := LinearEquiv.ofFinrankEq E (Module.Dual ℝ E) hDim
  have hS : Surjective (A.symm.toLinearMap.comp G) :=
    LinearMap.surjective_of_injective (A.symm.injective.comp hGi)
  obtain ⟨u,hu⟩ := hS (A.symm ((B T).comp D))
  have hG := A.symm.injective hu
  exact ⟨u,fun w => (congrArg (fun f : Module.Dual ℝ E => f w) hG).symm⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_spacelike_sweep_tangent_projection