import TOD6_HORIZON_ACTUAL_UNIT_AUX_NULL_SPRAY_SMOOTH_R6
open Set Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
/-- Full chain rule with the original chart connection. If dt/ds=a(t)
and the original velocity v has nonaffinity rawRate, the normalized one
a v has nonaffinity a' + a rawRate in the new parameter. -/
theorem other_end_actual_native_reparametrized_null_velocity_has_nonaffinity_equal_to_clock_derivative_plus_scaled_old_coefficient
    (G:Cov2) (x v:ℝ→SpaceTimeModel) (a ψ:ℝ→ℝ) (s δ rawRate:ℝ)
    (hv:HasDerivAt v (rawRate • v (ψ s)-chartGamma G (x (ψ s)) (v (ψ s)) (v (ψ s))) (ψ s))
    (ha:HasDerivAt a δ (ψ s)) (hψ:HasDerivAt ψ (a (ψ s)) s) :
    let L:=fun u:ℝ => a (ψ u) • v (ψ u)
    ∃ d:SpaceTimeModel,HasDerivAt L d s ∧ d+chartGamma G (x (ψ s)) (L s) (L s)=
      (δ+a (ψ s)*rawRate) • L s := by
  dsimp only
  have hDerivative:=(ha.smul hv).scomp s hψ
  refine ⟨_,hDerivative,?_⟩
  let r:=a (ψ s)
  let k:=v (ψ s)
  let J:=chartGamma G (x (ψ s)) k k
  change r • (r • (rawRate • k-J)+δ • k)+chartGamma G (x (ψ s)) (r • k) (r • k)=(δ+r*rawRate) • (r • k)
  have hConn : chartGamma G (x (ψ s)) (r • k) (r • k)=(r*r) • J := by
    simp only [map_smul,smul_apply,smul_smul,J]
  rw [hConn]
  simp only [smul_add,smul_sub,smul_smul]
  module

end
end EMClassification
#print axioms EMClassification.other_end_actual_native_reparametrized_null_velocity_has_nonaffinity_equal_to_clock_derivative_plus_scaled_old_coefficient
