import TOD6_HORIZON_GENERATOR_NULL_SPACELIKE_TRANSVERSE_R2

open Set Function
namespace EMClassification
noncomputable section

/-- No actual nonzero null covector annihilates the image of a
three-dimensional spacelike derivative. Avoid choosing a separate
orthonormal frame for the given physical cut inclusion. -/
theorem horizon_null_covector_nonzero_on_actual_spacelike_derivative
    (B : ChartBilinear) (J : SpaceModel →L[ℝ] SpaceTimeModel)
    (k V : SpaceTimeModel) (hk : k ≠ 0) (hk₀ : B k k = 0)
    (hV : B k V ≠ 0) (hPos : ∀ v : SpaceModel, v ≠ 0 → 0 < B (J v) (J v)) :
    ∃ v : SpaceModel, B k (J v) ≠ 0 := by
  by_contra! h
  let F : (ℝ × SpaceModel) →ₗ[ℝ] SpaceTimeModel :=
    { toFun := fun q => q.1 • k + J q.2
      map_add' := by
        intro q r
        simp only [Prod.fst_add,Prod.snd_add,add_smul,map_add]
        abel
      map_smul' := by
        intro r q
        simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_add,smul_smul,
          RingHom.id_apply,smul_eq_mul] }
  have hF₀ (q : ℝ × SpaceModel) (hq : F q = 0) : q = 0 := by
    have he : J q.2 = -(q.1 • k) := eq_neg_of_add_eq_zero_right (show q.1 • k + J q.2 = 0 from hq)
    have hq₂ : q.2 = 0 := by
      by_contra hne
      have hQ := hPos q.2 hne
      simp only [he,map_neg,neg_apply,neg_zero,map_smul,smul_apply,smul_eq_mul,hk₀,mul_zero] at hQ
      exact (lt_irrefl (0:ℝ)) hQ
    have hq₁ : q.1 = 0 := by
      have hS : q.1 • k = 0 := by
        change q.1 • k + J q.2 = 0 at hq
        rwa [hq₂,map_zero,add_zero] at hq
      exact (smul_eq_zero.mp hS).resolve_right hk
    exact Prod.ext hq₁ hq₂
  have hi : Injective F := (injective_iff_map_eq_zero F).mpr hF₀
  have hdim : Module.finrank ℝ (ℝ × SpaceModel) = Module.finrank ℝ SpaceTimeModel := by
    rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
  obtain ⟨q,hq⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=F) hdim).mp hi V
  apply hV
  rw [← hq]
  change B k (q.1 • k + J q.2) = 0
  simp only [map_add,map_smul,smul_eq_mul,hk₀,h,mul_zero,add_zero]

end
end EMClassification
#print axioms EMClassification.horizon_null_covector_nonzero_on_actual_spacelike_derivative
