import TOD2_REALIZATION_KN_ACTUAL_BL_OBSERVER_BLEND_SMOOTH_ROWS_R7

/-! The converse uses only the ingoing sign. Its cutoff is exactly
one on the whole attached side and throughout an exterior buffer,
so the observer never needs a two-sign BL time selector. -/
namespace EMClassification.KNConverse
open Set Filter Function TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000

def knActualOnlyIngoingBump (P:Parameters) (ρ:ℝ) (r:ℝ) : ℝ :=
  Real.smoothTransition (2-3*(r-outer P)/ρ)

theorem kn_actual_only_ingoing_bump_smooth_and_exact_plateaux
    (P:Parameters) (ρ:ℝ) (ρ0:0<ρ) :
    ContDiff ℝ ∞ (knActualOnlyIngoingBump P ρ)∧
    (∀r,0≤knActualOnlyIngoingBump P ρ r∧knActualOnlyIngoingBump P ρ r≤1)∧
    (∀r,r≤outer P+ρ/3 → knActualOnlyIngoingBump P ρ r=1)∧
    (∀r,outer P+2*ρ/3≤r → knActualOnlyIngoingBump P ρ r=0) := by
  refine ⟨Real.smoothTransition.contDiff.comp (by fun_prop),?_,?_,?_⟩
  · intro r
    exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · intro r h
    apply Real.smoothTransition.one_of_one_le
    have T:3*(r-outer P)/ρ≤1:=(div_le_iff₀ ρ0).mpr (by linarith only [h])
    linarith only [T]
  · intro r h
    apply Real.smoothTransition.zero_of_nonpos
    have T:2≤3*(r-outer P)/ρ:=(le_div_iff₀ ρ0).mpr (by linarith only [h])
    linarith only [T]

theorem kn_actual_only_ingoing_old_azimuth_den_positive_on_same_band
    (P:Parameters) (r s:ℝ) (r0:0<r) (s0:0≤s) (s1:s≤1)
    (h:radialDelta P r≤radialA P r/2) : 0<azimuthB P r s := by
  let A:=radialA P r
  let Δ:=radialDelta P r
  let a:=P.spin
  have A0:0<A:=by unfold A radialA;positivity
  have A1 : a^2≤A := by unfold A a radialA; nlinarith only [sq_nonneg r]
  have h₀ : a^2*s≤A := (mul_le_mul_of_nonneg_left s1 (sq_nonneg a)).trans (by simpa only [mul_one] using A1)
  have ap : 0≤a^2*s:=mul_nonneg (sq_nonneg a) s0
  have H := mul_le_mul_of_nonneg_left h ap
  have H₁ := mul_le_mul_of_nonneg_right h₀ (half_pos A0).le
  change 0<A^2-a^2*Δ*s
  nlinarith only [H,H₁,sq_pos_of_pos A0]

theorem kn_actual_only_ingoing_ratio_smooth_at_nonzero (y:ℝ) (hy:y≠0) :
    ContMDiffAt RModel RModel ∞ (fun t:ℝ=>t⁻¹) y := by
  apply ContDiffAt.contMDiffAt
  rw [show (fun t:ℝ=>t⁻¹)=((fun _:ℝ=>(1:ℝ))/(id:ℝ→ℝ)) by
    funext t
    exact (one_div t).symm]
  exact contDiffAt_const.div contDiffAt_id hy

theorem kn_actual_only_ingoing_horizon_shift_smooth_at_nonzero (P:Parameters) (r s:ℝ)
    (B0:azimuthB P r s≠0) :
    ContDiffAt ℝ ∞ (fun x:ℝ×ℝ=>horizonShift P x.1 x.2) (r,s) := by
  unfold horizonShift
  apply ContDiffAt.div
  · simp only [radialDelta,radialA]
    fun_prop
  · simp only [azimuthB,radialDelta,radialA]
    fun_prop
  · exact B0

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_only_ingoing_bump_smooth_and_exact_plateaux
#print axioms EMClassification.KNConverse.kn_actual_only_ingoing_old_azimuth_den_positive_on_same_band
#print axioms EMClassification.KNConverse.kn_actual_only_ingoing_ratio_smooth_at_nonzero
#print axioms EMClassification.KNConverse.kn_actual_only_ingoing_horizon_shift_smooth_at_nonzero
