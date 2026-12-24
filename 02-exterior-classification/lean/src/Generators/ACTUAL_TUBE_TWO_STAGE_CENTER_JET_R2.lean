import TOD6_HORIZON_GENERATOR_ACTUAL_EXP_LAUNCH_DERIVATIVE

open Set Function
namespace EMClassification
noncomputable section

theorem horizon_actual_tube_zero_height_velocity_jet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : E → ℝ} {N : E → SpaceTimeModel}
    {R : E →L[ℝ] ℝ} {S : E →L[ℝ] SpaceTimeModel} {p : E}
    (hr : HasFDerivAt r R p) (hN : HasFDerivAt N S p) (h0 : r p = 0) :
    HasFDerivAt (fun x => r x • N x) (R.smulRight (N p)) p := by
  have h := hr.smul hN
  change HasFDerivAt (fun x => r x • N x) _ p at h
  rwa [h0,zero_smul,zero_add] at h

/-- A two-stage true geodesic launch: first the tangent screen disk,
then the radial null line. At (b,r)=(0,0), the differential is precisely
the sum of the central generator and the three transverse columns. -/
theorem ActualChartIVP.actual_tube_two_stage_center_jet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP G O z)
    {F E₁ E₂ N : E → SpaceTimeModel} {b₁ b₂ r : E → ℝ}
    {D_F D₁ D₂ D_N : E →L[ℝ] SpaceTimeModel}
    {B₁ B₂ R : E →L[ℝ] ℝ} {p : E}
    (hF : HasFDerivAt F D_F p) (hE₁ : HasFDerivAt E₁ D₁ p)
    (hE₂ : HasFDerivAt E₂ D₂ p) (hN : HasFDerivAt N D_N p)
    (hb₁ : HasFDerivAt b₁ B₁ p) (hb₂ : HasFDerivAt b₂ B₂ p) (hr : HasFDerivAt r R p)
    (hFp : F p = z) (h₁ : b₁ p = 0) (h₂ : b₂ p = 0) (hR : r p = 0) :
    let F₀ := fun x => A.exp (F x,b₁ x • E₁ x + b₂ x • E₂ x)
    HasFDerivAt (fun x => A.exp (F₀ x,r x • N x))
      (D_F+(B₁.smulRight (E₁ p)+B₂.smulRight (E₂ p))+R.smulRight (N p)) p := by
  dsimp only
  have h₁J := horizon_actual_tube_zero_height_velocity_jet hb₁ hE₁ h₁
  have h₂J := horizon_actual_tube_zero_height_velocity_jet hb₂ hE₂ h₂
  have hRJ := horizon_actual_tube_zero_height_velocity_jet hr hN hR
  have hF₀ := A.exp_same_launch_hasFDerivAt hF (h₁J.add h₂J) hFp
    (show b₁ p • E₁ p + b₂ p • E₂ p = 0 by rw [h₁,h₂,zero_smul,zero_smul,add_zero])
  have he₀ : A.exp (F p,b₁ p • E₁ p + b₂ p • E₂ p) = z := by
    rw [hFp,h₁,h₂,zero_smul,zero_smul,add_zero]
    exact congrArg Prod.snd A.joint_rest
  exact A.exp_same_launch_hasFDerivAt hF₀ hRJ he₀ (by rw [hR,zero_smul])

end
end EMClassification
#print axioms EMClassification.horizon_actual_tube_zero_height_velocity_jet
#print axioms EMClassification.ActualChartIVP.actual_tube_two_stage_center_jet