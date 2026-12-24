import TOD6_OTHER_END_ACTUAL_COMPLETE_CORNER_STATE_WITH_SAME_SIGNED_FIELDS_AND_HESSIANS_R2
import TOD6_OTHER_END_ACTUAL_ZERO_CURVE_FIRST_AND_SECOND_SAME_SHEET_JETS
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- Both future spatial normals read the same K(t,t) on the intrinsic
acceleration of the original corner curve. The opposite signs of the
two true defining functions and of their Hessian sources cancel. -/
theorem OtherEndOriginalCornerSheetRoom.actual_signed_hessians_give_both_tangencies_and_the_same_genuine_acceleration
    {Q : OriginalKIDEndContext (M:=M) (S:=S)} {x₀ : Q.raw.outside} {s : ℝ}
    (B : OtherEndOriginalCornerSheetRoom Q x₀ s) (c : ℝ → SpaceModel) (t : ℝ)
    (hx : c t=B.c.x) (hc : ContDiffAt ℝ 2 c t)
    (hZero : ∀ᶠ z in 𝓝 t, B.f (c z)=0 ∧ B.g (c z)=0) :
    let x := B.c.x
    let u := deriv c t
    let a := deriv (deriv c) t
    let G := normCutIntrinsicGamma Q.endMetric x u u
    let K := endMatrixPair (Q.endSecond x) u u
    let H := Q.raw.otherEndActualCutBilinear Q.selectedEnd x
    H B.c.v u=0 ∧ H B.c.w u=0 ∧ H B.c.v (a+G)=K ∧ H B.c.w (a+G)=K := by
  intro x u a G K H
  have hf : ContDiffAt ℝ 2 B.f (c t) := hx.symm ▸ B.f_smooth.of_le (by simp)
  have hg : ContDiffAt ℝ 2 B.g (c t) := hx.symm ▸ B.g_smooth.of_le (by simp)
  obtain ⟨hf₁,hf₂⟩ := other_end_actual_zero_curve_has_both_native_signed_constraint_jets
    B.f c t hf hc (hZero.mono (fun _ h => h.1))
  obtain ⟨hg₁,hg₂⟩ := other_end_actual_zero_curve_has_both_native_signed_constraint_jets
    B.g c t hg hc (hZero.mono (fun _ h => h.2))
  rw [hx] at hf₁ hf₂ hg₁ hg₂
  have hF (z : SpaceModel) : fderiv ℝ B.f x z= -(B.κ * H B.c.v z) := by
    rw [B.f_row,map_neg,LinearMap.neg_apply]; ring
  have hG (z : SpaceModel) : fderiv ℝ B.g x z=B.μ * H B.c.w z := B.g_row z
  have hHv : H B.c.v u=0 := by
    have eq : B.κ * H B.c.v u=0 := by
      apply neg_eq_zero.mp
      exact (hF u).symm.trans hf₁
    exact (mul_eq_zero.mp eq).resolve_left B.κ_pos.ne'
  have hHw : H B.c.w u=0 := (mul_eq_zero.mp ((hG u).symm.trans hg₁)).resolve_left B.μ_pos.ne'
  have hHf := B.f_Hessian u u hf₁ hf₁
  have hHg := B.g_Hessian u u hg₁ hg₁
  change fderiv ℝ (fderiv ℝ B.f) x u u - fderiv ℝ B.f x G = K*B.κ at hHf
  change fderiv ℝ (fderiv ℝ B.g) x u u - fderiv ℝ B.g x G = K*(-B.μ) at hHg
  change fderiv ℝ (fderiv ℝ B.f) x u u + fderiv ℝ B.f x a=0 at hf₂
  change fderiv ℝ (fderiv ℝ B.g) x u u + fderiv ℝ B.g x a=0 at hg₂
  refine ⟨hHv,hHw,?_,?_⟩
  · apply mul_left_cancel₀ B.κ_pos.ne'
    calc
      B.κ * H B.c.v (a+G) = -fderiv ℝ B.f x (a+G) := by rw [hF,neg_neg]
      _ = -(fderiv ℝ B.f x a + fderiv ℝ B.f x G) := by rw [map_add]
      _ = B.κ*K := by rw [mul_comm B.κ K]; linarith only [hf₂,hHf]
  · apply mul_left_cancel₀ B.μ_pos.ne'
    calc
      B.μ * H B.c.w (a+G) = fderiv ℝ B.g x (a+G) := (hG (a+G)).symm
      _ = fderiv ℝ B.g x a + fderiv ℝ B.g x G := map_add _ _ _
      _ = B.μ*K := by rw [mul_neg,mul_comm K B.μ] at hHg; linarith only [hg₂,hHg]

end
end EMClassification
#print axioms EMClassification.OtherEndOriginalCornerSheetRoom.actual_signed_hessians_give_both_tangencies_and_the_same_genuine_acceleration
