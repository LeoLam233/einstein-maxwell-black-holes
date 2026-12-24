import TOD6_OTHER_END_ACTUAL_ONE_NONZERO_AXIS_CAP_OR_NO_HIGH_PAIRING_R4
import TOD6_OTHER_END_ACTUAL_SAME_PAIRING_SMALL_NATIVE_PROJECTION_AND_DISKS
open Set Filter Function Metric MeasureTheory
open scoped Topology ENNReal
namespace EMClassification
noncomputable section

/-- The size of the field itself selects the cap used consistently
by the physical disk lift and its area obstruction. The lift starts
above twice the threshold that remains available at an endpoint. -/
theorem other_end_actual_inward_pressure_cap_and_disk_assembly
    {A : Type*} (pos : A → SpaceModel) (u : A → SpaceModel) (u₀ : SpaceModel)
    (ν : A → Set SpaceModel)
    (h : A → SpaceModel →ₗ[ℝ] SpaceModel →ₗ[ℝ] ℝ) (f : A → ℝ)
    (a C : ℝ) (ha : 0 < a) (hC : 0 < C)
    (hN : ∀ l : A, (ν l).Nonempty)
    (hF : ∀ l n, n ∈ ν l → f l = h l (u l) n)
    (hOp : ∀ l w n, n ∈ ν l → |h l w n| ≤ C*‖w‖)
    (R : ℝ) (hU : ∀ l, R < ‖pos l‖ → ‖u l-u₀‖ ≤ a/(4*C))
    (Ω : ℝ → Set SpaceModel)
    (hArea : ∀ e ≠ 0, ∀ P : SpaceModel →L[ℝ] LabelPlane,
      (∀ v, ‖P v‖ ≤ ‖v‖) → (∀ v, P v = 0 ↔ v ∈ ℝ ∙ e) →
      ∃ r : ℝ, volume (P '' Ω r) < (⊤ : ENNReal))
    (hDisk : ∀ e ≠ 0,
      (∀ l, R < ‖pos l‖ → a ≤ f l → ∀ n ∈ ν l, a/2 ≤ h l e n) →
      ∀ (P : SpaceModel →L[ℝ] LabelPlane) (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel),
      (∀ z, P (E z) = z.1) → E (0,1) = e →
      ∀ c : ℝ, ∃ r > 0, ∃ b : ℝ,
        ∀ l : A, b < ‖pos l‖ → 2*a ≤ f l → ball (P (pos l)) r ⊆ P '' Ω c) :
    ∃ B : ℝ, ∀ l : A, B < ‖pos l‖ → f l < 2*a := by
  rcases other_end_actual_one_nonzero_axis_cap_or_no_far_high_pairing
    pos u u₀ ν h f a C ha hC hN hF hOp R hU with hSmall | ⟨U,hUo,hUn,hU₀,hCap⟩
  · exact ⟨R,fun l hl => (hSmall l hl).trans (by linarith)⟩
  · exact other_end_actual_same_pairing_eventually_small_from_native_fixed_projection_and_disks
      pos f (2*a) Ω U hUo hUn (fun e he => hArea e (hU₀ e he))
      (fun e he => hDisk e (hU₀ e he) (hCap e he))

end
end EMClassification
#print axioms EMClassification.other_end_actual_inward_pressure_cap_and_disk_assembly