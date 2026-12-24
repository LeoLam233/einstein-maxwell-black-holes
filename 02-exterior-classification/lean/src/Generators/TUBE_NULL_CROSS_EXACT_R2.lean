import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
import TOD6_HORIZON_GENERATOR_ORTHOGONALITY_ODE_R3

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem horizon_generator_tube_null_cross_height_derivative
    (G : Cov2) (Ψ : E → SpaceTimeModel) (x w n : E)
    (hJet : MetricJetAt G (Ψ x)) (hDet : (G (Ψ x)).det ≠ 0)
    (hSym : ∀ u v, chartB G (Ψ x) u v = chartB G (Ψ x) v u)
    (hΨ : ContDiffAt ℝ (1+1) Ψ x)
    (hAffine : immersionA G Ψ x n = 0)
    (hNull : (fun y => immersionMetric G Ψ y n n) =ᶠ[𝓝 x] 0) :
    immersionDM G Ψ x n w n = 0 := by
  have h := immersionA_koszul (j:=Ψ) hJet hDet hSym hΨ w n
  rw [hAffine,map_zero] at h
  have hd : fderiv ℝ (fun y => immersionMetric G Ψ y n n) x = fderiv ℝ (0 : E → ℝ) x := hNull.fderiv_eq
  have hNN : immersionDM G Ψ x w n n = 0 := by
    unfold immersionDM
    rw [hd]
    simp
  rwa [hNN,zero_div,sub_zero,eq_comm] at h

theorem horizon_generator_tube_null_cross_exact
    (G : Cov2) (Ψ : E → SpaceTimeModel) (x w n : E) {a b : ℝ} (hab : a ≤ b)
    (hG : ∀ t ∈ Icc a b, MetricJetAt G (Ψ (x+t • n)) ∧
      (G (Ψ (x+t • n))).det ≠ 0 ∧ ∀ u v, chartB G (Ψ (x+t • n)) u v = chartB G (Ψ (x+t • n)) v u)
    (hΨ : ∀ t ∈ Icc a b, ContDiffAt ℝ (1+1) Ψ (x+t • n))
    (hAff : ∀ t ∈ Icc a b, immersionA G Ψ (x+t • n) n = 0)
    (hNull : ∀ t ∈ Icc a b, (fun y => immersionMetric G Ψ y n n) =ᶠ[𝓝 (x+t • n)] 0) :
    immersionMetric G Ψ (x+b • n) w n = immersionMetric G Ψ (x+a • n) w n := by
  let f := fun t : ℝ => immersionMetric G Ψ (x+t • n) w n
  apply horizon_generator_scalar_constant_from_zero_deriv f a b hab
  intro t ht
  obtain ⟨hJet,hD,hS⟩ := hG t ht
  have hLine : HasDerivAt (fun t : ℝ => x+t • n) n t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const n).const_add x
  have hf := (immersionMetric_diff (j:=Ψ) hJet (hΨ t ht) w n).hasFDerivAt.comp_hasDerivAt t hLine
  have hh := horizon_generator_tube_null_cross_height_derivative G Ψ (x+t • n) w n hJet hD hS
    (hΨ t ht) (hAff t ht) (hNull t ht)
  change HasDerivAt f (immersionDM G Ψ (x+t • n) n w n) t at hf
  rwa [hh] at hf

end
end EMClassification
#print axioms EMClassification.horizon_generator_tube_null_cross_exact
