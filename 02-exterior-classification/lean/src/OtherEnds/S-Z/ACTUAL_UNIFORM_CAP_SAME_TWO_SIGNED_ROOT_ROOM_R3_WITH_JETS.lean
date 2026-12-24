import TOD6_OTHER_END_ACTUAL_EXISTING_ROOT_FIXED_PRESSURE_NORM
import TOD6_OTHER_END_ACTUAL_TWO_C1_ROOT_GERMS_LIPSCHITZ_ROOM_R4
import TOD6_OTHER_END_ACTUAL_WRITTEN_ROOT_CARTESIAN_LIPSCHITZ

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The uniform physical cap licenses the actual maximum-root room,
with the same projection and same original strict side. The local
radius shrinks; the Lipschitz price is fixed before its center. -/
theorem other_end_actual_two_active_constraints_pay_root_room_and_both_center_jet_prices
    (D : Set SpaceModel) (f g : SpaceModel → ℝ) (x e v w : SpaceModel)
    (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel) (hE : E (0,1) = e)
    (hf : f x = 0) (hg : g x = 0)
    (hF : ContDiffAt ℝ ∞ f x) (hG : ContDiffAt ℝ ∞ g x)
    (H : SpaceModel →ₗ[ℝ] SpaceModel →ₗ[ℝ] ℝ) (κ μ a C : ℝ) (B : NNReal)
    (hκ : 0 < κ) (hμ : 0 < μ) (ha : 0 < a) (hC : 0 ≤ C)
    (hB : C*‖E.toContinuousLinearMap‖/a < (B : ℝ))
    (hV : a ≤ H v e) (hW : a ≤ H w e)
    (hVb : ∀ u, |H v u| ≤ C*‖u‖) (hWb : ∀ u, |H w u| ≤ C*‖u‖)
    (hDf : ∀ u, fderiv ℝ f x u = κ*H v u)
    (hDg : ∀ u, fderiv ℝ g x u = μ*H w u)
    (hSign : ∀ᶠ q in 𝓝 x, q ∈ D ↔ 0 < f q ∧ 0 < g q) :
    let Q := fun z : LabelPlane × ℝ => x+E z
    ∃ s t : LabelPlane → ℝ, s 0 = 0 ∧ t 0 = 0 ∧
      ContDiffAt ℝ ∞ s 0 ∧ ContDiffAt ℝ ∞ t 0 ∧
      ‖fderiv ℝ s 0‖ < (B:ℝ) ∧ ‖fderiv ℝ t 0‖ < (B:ℝ) ∧
      ∃ r > 0, ∃ ρ > 0,
      LipschitzOnWith B (fun y => max (s y) (t y)) (ball 0 r) ∧
      (∀ y z : LabelPlane, y ∈ ball 0 r → z ∈ ball 0 r →
        dist (Q (y,max (s y) (t y))) (Q (z,max (s z) (t z))) ≤
          (‖E.toContinuousLinearMap‖ * max 1 (B:ℝ)) * dist y z) ∧
      ∀ y ∈ ball 0 r,
        (s y ∈ Ioo (-ρ) ρ ∧ f (Q (y,s y)) = 0) ∧
        (t y ∈ Ioo (-ρ) ρ ∧ g (Q (y,t y)) = 0) ∧
        StrictMonoOn (fun z => f (Q (y,z))) (Ioo (-ρ) ρ) ∧
        StrictMonoOn (fun z => g (Q (y,z))) (Ioo (-ρ) ρ) ∧
        (∀ z ∈ Ioo (-ρ) ρ, Q (y,z) ∈ D ↔ 0 < f (Q (y,z)) ∧ 0 < g (Q (y,z))) := by
  intro Q
  have hF1 : ContDiffAt ℝ 1 f x := hF.of_le (by simp)
  have hG1 : ContDiffAt ℝ 1 g x := hG.of_le (by simp)
  have hfd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hF1.eventually (by simp)).mono (fun _ h => h.differentiableAt (by simp))
  have hgd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hG1.eventually (by simp)).mono (fun _ h => h.differentiableAt (by simp))
  have hP : 0 < fderiv ℝ f x e := by rw [hDf]; exact mul_pos hκ (ha.trans_le hV)
  have hQ' : 0 < fderiv ℝ g x e := by rw [hDg]; exact mul_pos hμ (ha.trans_le hW)
  obtain ⟨s,t,hs,ht,hS,hT,hdS,hdT,r,hr,ρ,hρ,hRoom⟩ :=
    other_end_actual_two_signed_constraints_same_projection_and_exact_center_slopes
      D f g x e E hE hf hg hF hG hfd hgd hP hQ' hSign
  have hS' := other_end_actual_existing_signed_root_obeys_same_pressure_norm E e x v f s H κ a C
    hκ ha hC hV hVb hDf hdS
  have hT' := other_end_actual_existing_signed_root_obeys_same_pressure_norm E e x w g t H μ a C
    hμ ha hC hW hWb hDg hdT
  obtain ⟨u,hu,_,_,hMax⟩ :=
    other_end_actual_two_C1_root_germs_give_common_lipschitz_max_room 0 s t B
      (hS.of_le (by simp)) (hT.of_le (by simp)) (hS'.trans_lt hB) (hT'.trans_lt hB)
  let r' := min r u
  have hr' : 0 < r' := lt_min hr hu
  have hLip := hMax.mono (ball_subset_ball (min_le_right r u))
  refine ⟨s,t,hs,ht,hS,hT,hS'.trans_lt hB,hT'.trans_lt hB,r',hr',ρ,hρ,hLip,?_,?_⟩
  · intro y z hy hz
    exact other_end_actual_written_root_lift_cartesian_lipschitz E x _ _ B hLip y hy z hz
  · exact fun y hy => hRoom y (ball_subset_ball (min_le_left r u) hy)

end
end EMClassification
#print axioms EMClassification.other_end_actual_two_active_constraints_pay_root_room_and_both_center_jet_prices