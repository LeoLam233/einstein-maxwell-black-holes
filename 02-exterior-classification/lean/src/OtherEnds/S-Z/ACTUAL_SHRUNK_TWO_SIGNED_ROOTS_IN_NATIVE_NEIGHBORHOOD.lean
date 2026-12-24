import TOD6_OTHER_END_ACTUAL_TWO_ROOT_ROOM_SHRINKS_COMMON_HEIGHT
import TOD6_OTHER_END_ACTUAL_TWO_ROOT_BOUNDARY_PROJ_INJ
open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 550000

/-- The same two signed fields retain their exact roots, strict upper
epigraph, and bounded slope after shrinking inside any native neighborhood.
All points at the common halfway height are strictly inside. -/
theorem other_end_actual_two_signed_roots_shrink_inside_native_open_room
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
    (hSign : ∀ᶠ q in 𝓝 x, q ∈ D ↔ 0 < f q ∧ 0 < g q)
    (Good : Set SpaceModel) (hGood : Good ∈ 𝓝 x) :
    let Q := fun z : LabelPlane × ℝ => x+E z
    ∃ s t : LabelPlane → ℝ, s 0 = 0 ∧ t 0 = 0 ∧
      ContDiffAt ℝ ∞ s 0 ∧ ContDiffAt ℝ ∞ t 0 ∧
      ‖fderiv ℝ s 0‖ < (B:ℝ) ∧ ‖fderiv ℝ t 0‖ < (B:ℝ) ∧
      ∃ δ > 0, ∃ τ > 0,
      LipschitzOnWith B (fun y => max (s y) (t y)) (ball 0 δ) ∧
      (∀ y z : LabelPlane, y ∈ ball 0 δ → z ∈ ball 0 δ →
        dist (Q (y,max (s y) (t y))) (Q (z,max (s z) (t z))) ≤
          (‖E.toContinuousLinearMap‖ * max 1 (B:ℝ)) * dist y z) ∧
      (∀ y ∈ ball 0 δ, ∀ u ∈ Ioo (-τ) τ, Q (y,u) ∈ Good) ∧
      ∀ y ∈ ball 0 δ,
      (s y ∈ Ioo (-τ/2) (τ/2) ∧ t y ∈ Ioo (-τ/2) (τ/2)) ∧
      f (Q (y,s y)) = 0 ∧ g (Q (y,t y)) = 0 ∧
      StrictMonoOn (fun z => f (Q (y,z))) (Ioo (-τ) τ) ∧
      StrictMonoOn (fun z => g (Q (y,z))) (Ioo (-τ) τ) ∧
      (∀ u ∈ Ioo (-τ) τ, Q (y,u) ∈ D ↔ max (s y) (t y) < u) := by
  let Q (u : LabelPlane × ℝ) := x+E u
  obtain ⟨s,t,hs,ht,hS,hT,hs',ht',r,hr,ρ,hρ,hLip,hDist,hRoom⟩ :=
    other_end_actual_two_active_constraints_pay_root_room_and_both_center_jet_prices
      D f g x e v w E hE hf hg hF hG H κ μ a C B hκ hμ ha hC hB hV hW hVb hWb hDf hDg hSign
  have hQ0 : Q (0,0) = x := by simp only [Q,←Prod.zero_eq_mk,map_zero,add_zero]
  have hQ : Continuous Q := continuous_const.add E.continuous
  have hGood' : Good ∈ 𝓝 (Q (0,0)) := hQ0.symm ▸ hGood
  obtain ⟨δ,hδ,τ,hτ,hδr,hτρ,hRoots,hMap⟩ :=
    other_end_actual_centered_two_root_room_shrinks_with_common_interior_height
      Q Good hQ.continuousAt hGood' s t hs ht hS.continuousAt hT.continuousAt r ρ hr hρ
  have hI : Ioo (-τ) τ ⊆ Ioo (-ρ) ρ := fun _ h => ⟨(neg_le_neg hτρ).trans_lt h.1,h.2.trans_le hτρ⟩
  refine ⟨s,t,hs,ht,hS,hT,hs',ht',δ,hδ,τ,hτ,hLip.mono (ball_subset_ball hδr),
    fun y z hy hz => hDist y z (ball_subset_ball hδr hy) (ball_subset_ball hδr hz),
    fun y hy u hu => @hMap (y,u) ⟨hy,hu⟩,?_⟩
  intro y hy
  obtain ⟨h₁,h₂,hm,hn,hSign'⟩ := hRoom y (ball_subset_ball hδr hy)
  refine ⟨hRoots y hy,h₁.2,h₂.2,hm.mono hI,hn.mono hI,?_⟩
  intro u hu
  have h := other_end_actual_two_active_axis_roots_read_whole_side
    (fun z => f (Q (y,z))) (fun z => g (Q (y,z))) (s y) (t y) (Ioo (-ρ) ρ)
    h₁.1 h₂.1 h₁.2 h₂.2 hm hn u (hI hu)
  exact (hSign' u (hI hu)).trans h.1

end
end EMClassification
#print axioms EMClassification.other_end_actual_two_signed_roots_shrink_inside_native_open_room
