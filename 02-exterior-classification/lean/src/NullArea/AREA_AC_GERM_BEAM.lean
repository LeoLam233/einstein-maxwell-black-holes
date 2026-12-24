import NULL_AREA_PROJECTED_DET_REGULARITY
import NULL_AREA_AFFINE_ABS_REGULARITY_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- At a physical focal point, the smooth signed projection can
cross zero. This template forms the actual normalized unsigned
area from a positive regular pairing before any integration. -/
theorem nullArea_rayAC_germ_of_beam {r x : ℝ} {A : ℝ → ℝ}
    (c : ℝ → SpaceModel) {F : SpaceModel → SpaceModel} {v k : SpaceModel → ℝ}
    (hc : ContDiffAt ℝ 1 c x)
    (hF : ContDiffAt ℝ (1+1) F (c x))
    (hv : ContDiffAt ℝ 1 v (c x)) (hk : ContDiffAt ℝ 1 k (c x))
    (hk0 : 0 < k (c x))
    (he : ∀ᶠ t in 𝓝[uIcc 0 r] x, 0 ≤ v (c t) ∧
      0 < k (c t) ∧ v (c t) * |(fderiv ℝ F (c t)).det| = k (c t) * A t) :
    ∃ J : ℝ → ℝ, ContDiffAt ℝ 1 J x ∧ A =ᶠ[𝓝[uIcc 0 r] x] (fun t => ‖J t‖) := by
  apply rayArea_local_abs_read (hv.comp x hc)
    ((nullArea_projectedDet_contDiffAt hF).comp x hc) (hk.comp x hc) hk0.ne'
  filter_upwards [he] with t ht
  refine ⟨div_nonneg ht.1 ht.2.1.le,?_⟩
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff ht.2.1.ne').mpr
  exact (mul_comm _ _).trans ht.2.2.symm

end
end EMClassification
#print axioms EMClassification.nullArea_rayAC_germ_of_beam
