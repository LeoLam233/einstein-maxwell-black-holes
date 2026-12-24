import TOD6_OTHER_END_ACTUAL_INTRINSIC_PROJECTED_ROOT_PRESSURE_FROM_SAME_ROOM_FREE_WITNESS
import TOD6_OTHER_END_ACTUAL_TWO_ROOTS_NATIVE_TANGENT_PRESSURE_COMPARISON_R2
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- The intrinsic pressure of the very same labelled maximum root
inherits the two smooth tangent prices. The witness direction at
nearby labels does not have to coincide with the fixed projection. -/
theorem other_end_actual_same_labelled_projected_pressure_local_lipschitz
    {M : Type*} [TopologicalSpace M] (j : SpaceModel → M) (A : Set M)
    (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel) (x : SpaceModel) (z : LabelPlane)
    (e : SpaceModel) (s t : LabelPlane → ℝ) (I : SpaceModel → Matrix Ix3 Ix3 ℝ)
    (U : SpaceModel → SpaceModel) (f g : SpaceModel → ℝ) (H : LabelPlane → ℝ)
    (a b B D C : ℝ) (hD : 0 ≤ D)
    (hC : D*(‖E.toContinuousLinearMap‖*max 1 B) < C) :
    let F := fun y : LabelPlane => x+E (y,s y)
    let G := fun y : LabelPlane => x+E (y,t y)
    let R := fun y : LabelPlane => x+E (y,max (s y) (t y))
    let U₁ := otherEndWrittenInwardPairing I f U
    let U₂ := otherEndWrittenInwardPairing I g U
    ContDiffAt ℝ 1 s z → ContDiffAt ℝ 1 t z →
    ‖fderiv ℝ s z‖ ≤ B → ‖fderiv ℝ t z‖ ≤ B →
    DifferentiableAt ℝ f (F z) → DifferentiableAt ℝ g (G z) →
    ContDiffAt ℝ 1 U₁ (F z) → ContDiffAt ℝ 1 U₂ (G z) →
    (f ∘ F) =ᶠ[𝓝 z] (fun _ => (0:ℝ)) →
    (g ∘ G) =ᶠ[𝓝 z] (fun _ => (0:ℝ)) →
    (∀ w, fderiv ℝ f (F z) w = 0 → |fderiv ℝ U₁ (F z) w| ≤ D*‖w‖) →
    (∀ w, fderiv ℝ g (G z) w = 0 → |fderiv ℝ U₂ (G z) w| ≤ D*‖w‖) →
    (∀ᶠ y in 𝓝 z,
      s y ∈ Ioo a b ∧ t y ∈ Ioo a b ∧ f (F y) = 0 ∧ g (G y) = 0 ∧
      StrictMonoOn (fun r => f (x+E (y,r))) (Ioo a b) ∧
      StrictMonoOn (fun r => g (x+E (y,r))) (Ioo a b) ∧
      ContinuousAt j (R y) ∧
      (∃ d, OtherEndWrittenInwardPressureAt j (R y) d (𝓝[A] (j (R y))) I U (H y)) ∧
      (∀ᶠ q in 𝓝 (R y), j q ∈ A ↔ (0 < f q ∧ 0 < g q)) ∧
      DifferentiableAt ℝ f (R y) ∧ DifferentiableAt ℝ g (R y) ∧
      0 < fderiv ℝ f (R y) e ∧ 0 < fderiv ℝ g (R y) e) →
    ∃ r > 0, ∀ u ∈ ball z r, ∀ v ∈ ball z r, dist (H u) (H v) ≤ C*dist u v := by
  intro F G R U₁ U₂ hS hT hBS hBT hf hg hU hV hF hG hUF hUG hRoom
  have hFc : ContDiffAt ℝ 1 F z := by
    have hE : ContDiffAt ℝ 1 (fun y : LabelPlane => E (y,s y)) z :=
      E.contDiff.contDiffAt.comp z (contDiffAt_id.prodMk hS)
    exact contDiffAt_const.add hE
  have hGc : ContDiffAt ℝ 1 G z := by
    have hE : ContDiffAt ℝ 1 (fun y : LabelPlane => E (y,t y)) z :=
      E.contDiff.contDiffAt.comp z (contDiffAt_id.prodMk hT)
    exact contDiffAt_const.add hE
  have hReads : ∀ᶠ y in 𝓝 z,
      H y = (if 0 ≤ (s-t) y then U₁ (F y) else U₂ (G y)) ∧
        ((s-t) y = 0 → U₁ (F y) = U₂ (G y)) := by
    filter_upwards [hRoom] with y hy
    obtain ⟨hs,ht,hfs,hgt,hF',hG',hj,⟨d,hP⟩,hSig,hf',hg',heF,heG⟩ := hy
    obtain ⟨hA,hEq⟩ := other_end_actual_intrinsic_projected_root_pressure_any_witness_direction
      j A (fun r => x+E (y,r)) d e a b (s y) (t y) f g hs ht hfs hgt hF' hG' I U (H y)
      hj hP hSig hf' hg' heF heG
    exact ⟨hA,fun h => hEq (sub_eq_zero.mp h)⟩
  exact other_end_actual_two_written_root_sections_pay_common_pairing_price
    E x z s t f g U₁ U₂ (hS.differentiableAt (by simp))
    (hT.differentiableAt (by simp)) B D C hD hBS hBT hC H
    (hU.comp z hFc) (hV.comp z hGc) hS hT hf hg (hU.differentiableAt (by simp))
    (hV.differentiableAt (by simp)) hF hG hUF hUG
    (hReads.mono fun _ h => h.2) (hReads.mono fun _ h => h.1)

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_labelled_projected_pressure_local_lipschitz
