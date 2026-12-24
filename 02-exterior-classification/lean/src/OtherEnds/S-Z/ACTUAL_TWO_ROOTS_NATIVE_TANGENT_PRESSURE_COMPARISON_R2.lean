import TOD6_OTHER_END_ACTUAL_WRITTEN_ROOT_SECTION_NATIVE_JET_PRICE_R2
import TOD6_OTHER_END_ACTUAL_OPEN_ROOM_CENTER_JETS_SWITCHED_LIP_R3
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- The common price for the two continued pairing functions comes from
their own original level derivatives and the same affine projection.
Switching at genuine tied roots uses equal physical values, not
matching derivatives or a finite switch hypothesis. -/
theorem other_end_actual_two_written_root_sections_pay_common_pairing_price
    (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel) (x : SpaceModel) (z : LabelPlane)
    (s t : LabelPlane → ℝ) (f g U V : SpaceModel → ℝ)
    (hDs : DifferentiableAt ℝ s z) (hDt : DifferentiableAt ℝ t z)
    (B M C : ℝ) (hM : 0 ≤ M) (hS : ‖fderiv ℝ s z‖ ≤ B) (hT : ‖fderiv ℝ t z‖ ≤ B)
    (hC : M*(‖E.toContinuousLinearMap‖*max 1 B) < C)
    (H : LabelPlane → ℝ) :
    let A := fun y : LabelPlane => x+E (y,s y)
    let D := fun y : LabelPlane => x+E (y,t y)
    let phase := s-t
    ContDiffAt ℝ 1 (U ∘ A) z → ContDiffAt ℝ 1 (V ∘ D) z →
    ContDiffAt ℝ 1 s z → ContDiffAt ℝ 1 t z →
    DifferentiableAt ℝ f (A z) → DifferentiableAt ℝ g (D z) →
    DifferentiableAt ℝ U (A z) → DifferentiableAt ℝ V (D z) →
    (f ∘ A) =ᶠ[𝓝 z] (fun _ => (0:ℝ)) →
    (g ∘ D) =ᶠ[𝓝 z] (fun _ => (0:ℝ)) →
    (∀ w, fderiv ℝ f (A z) w = 0 → |fderiv ℝ U (A z) w| ≤ M*‖w‖) →
    (∀ w, fderiv ℝ g (D z) w = 0 → |fderiv ℝ V (D z) w| ≤ M*‖w‖) →
    (∀ᶠ y in 𝓝 z, phase y = 0 → U (A y) = V (D y)) →
    (∀ᶠ y in 𝓝 z, H y = if 0 ≤ phase y then U (A y) else V (D y)) →
    ∃ r > 0, ∀ a ∈ ball z r, ∀ b ∈ ball z r, dist (H a) (H b) ≤ C*dist a b := by
  intro A D phase hUC hVC hCs hCt hF hG hU hV hF0 hG0 hUF hVG hTie hRead
  obtain ⟨hDA,hA⟩ := other_end_actual_written_root_section_has_native_first_jet_price E x s z hDs B hS
  obtain ⟨hDD,hD⟩ := other_end_actual_written_root_section_has_native_first_jet_price E x t z hDt B hT
  let L := ‖E.toContinuousLinearMap‖*max 1 B
  have hL : 0 ≤ L := mul_nonneg (norm_nonneg _) ((zero_le_one : (0:ℝ) ≤ 1).trans (le_max_left _ _))
  have hOne := other_end_actual_section_level_zero_pays_pairing_operator A U f z
    hDA.differentiableAt hU hF hF0 L M hL hM hA hUF
  have hTwo := other_end_actual_section_level_zero_pays_pairing_operator D V g z
    hDD.differentiableAt hV hG hG0 L M hL hM hD hVG
  have hUC₁ : ContDiffAt ℝ ((0:WithTop ENat)+1) (U ∘ A) z := hUC
  have hVC₁ : ContDiffAt ℝ ((0:WithTop ENat)+1) (V ∘ D) z := hVC
  exact other_end_actual_open_room_center_jets_switched_lip z C phase (U ∘ A) (V ∘ D) H
    ((hUC.eventually (by simp)).mono (fun _ h => h.differentiableAt (by simp)))
    ((hVC.eventually (by simp)).mono (fun _ h => h.differentiableAt (by simp)))
    hUC₁.fderiv_right_succ.continuousAt.norm hVC₁.fderiv_right_succ.continuousAt.norm (hOne.trans_lt hC) (hTwo.trans_lt hC)
    (((hCs.sub hCt).eventually (by simp)).mono (fun _ h => h.continuousAt)) hTie hRead

end
end EMClassification
#print axioms EMClassification.other_end_actual_two_written_root_sections_pay_common_pairing_price
