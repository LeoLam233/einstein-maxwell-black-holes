import TOD6_OTHER_END_ACTUAL_SAME_SIGNED_GERMS_FIRST_ORDER_SECTOR_R2
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section

theorem other_end_actual_one_active_positive_dual_is_same_ray
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A C : V →ₗ[ℝ] ℝ) (u v : V) (hU : A u = 1) (hV : C v ≠ 0)
    (hAC : ∀ z, 0 < A z → 0 ≤ C z) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, C z = c * A z := by
  have hKer (z : V) (hz : A z = 0) : C z = 0 := by
    by_contra hNz
    let t := -(C u+1) / C z
    have hAu : A (u+t • z) = 1 := by simp [hU,hz]
    have h := hAC (u+t • z) (by rw [hAu]; exact zero_lt_one)
    have ht : t * C z = -(C u+1) := div_mul_cancel₀ _ hNz
    rw [map_add,LinearMap.map_smul,smul_eq_mul,ht] at h
    linarith
  have hRead (z : V) : C z = C u * A z := by
    have h := hKer (z-A z • u) (by simp [hU])
    rw [map_sub,LinearMap.map_smul,smul_eq_mul] at h
    linarith only [h]
  have hNonneg := hAC u (by rw [hU]; exact zero_lt_one)
  have hNe : C u ≠ 0 := by
    intro h
    exact hV (by rw [hRead v,h,zero_mul])
  exact ⟨C u,lt_of_le_of_ne hNonneg hNe.symm,hRead⟩

/-- Two genuine one-active local defining functions for the same original
external side have the same cooriented differential ray. -/
theorem other_end_actual_one_active_signed_germ_is_same_ray
    (f g : SpaceModel → ℝ) (x u v : SpaceModel)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hf0 : f x = 0) (hg0 : g x = 0)
    (hu : fderiv ℝ f x u = 1) (hv : fderiv ℝ g x v ≠ 0)
    (hSame : ∀ᶠ y in 𝓝 x, 0 < f y ↔ 0 < g y) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : SpaceModel, fderiv ℝ g x z = c * fderiv ℝ f x z := by
  refine other_end_actual_one_active_positive_dual_is_same_ray
    (fderiv ℝ f x).toLinearMap (fderiv ℝ g x).toLinearMap u v hu hv ?_
  intro z hz
  exact (other_end_actual_same_two_signed_germs_weak_first_order_sector
    f f g g x z hf hf hg hg hf0 hf0 hg0 hg0
    (hSame.mono fun _ h => ⟨fun h' => ⟨h.mp h'.1,h.mp h'.2⟩,
      fun h' => ⟨h.mpr h'.1,h.mpr h'.2⟩⟩) hz hz).1
end
end EMClassification
#print axioms EMClassification.other_end_actual_one_active_positive_dual_is_same_ray
#print axioms EMClassification.other_end_actual_one_active_signed_germ_is_same_ray
