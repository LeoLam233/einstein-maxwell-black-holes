import TOD6_LORENTZ_TWO_METRIC_PLANE

open Set Function
namespace EMClassification.LorentzBoost
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The inverse Lorentz plane equations imply that the orthogonal
two-dimensional screens are mapped onto each other isometrically. -/
theorem screen_of_boost_plane_between
    (B C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (A : E ≃ₗ[ℝ] E) (hA : ∀ x y, C (A x) (A y) = B x y)
    (e e' m n : E) (γ σ : ℝ) (h : γ^2-σ^2 = 1)
    (hE : A e = γ • e' + σ • n) (hM : A m = σ • e' + γ • n) :
    A.symm e' = γ • e - σ • m ∧ A.symm n = γ • m - σ • e ∧
      ∀ x, (B e x = 0 ∧ B m x = 0 ↔ C e' (A x) = 0 ∧ C n (A x) = 0) := by
  have hγ : γ*γ-σ*σ = 1 := by nlinarith only [h]
  have he : A.symm e' = γ • e - σ • m := by
    apply A.injective
    rw [A.apply_symm_apply,map_sub,map_smul,map_smul,hE,hM]
    symm
    calc
      _ = (γ*γ-σ*σ) • e' := by module
      _ = _ := by rw [hγ,one_smul]
  have hn : A.symm n = γ • m - σ • e := by
    apply A.injective
    rw [A.apply_symm_apply,map_sub,map_smul,map_smul,hE,hM]
    symm
    calc
      _ = (γ*γ-σ*σ) • n := by module
      _ = _ := by rw [hγ,one_smul]
  refine ⟨he,hn,?_⟩
  intro x
  constructor
  · rintro ⟨h₀,h₁⟩
    have hE' := hA (A.symm e') x
    have hN' := hA (A.symm n) x
    rw [A.apply_symm_apply,he] at hE'
    rw [A.apply_symm_apply,hn] at hN'
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,h₀,h₁,mul_zero,sub_zero]
      at hE' hN'
    exact ⟨hE',hN'⟩
  · rintro ⟨h₀,h₁⟩
    have hE' := hA e x
    have hM' := hA m x
    rw [hE] at hE'
    rw [hM] at hM'
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,h₀,h₁,mul_zero,add_zero]
      at hE' hM'
    exact ⟨hE'.symm,hM'.symm⟩

end
end EMClassification.LorentzBoost
#print axioms EMClassification.LorentzBoost.screen_of_boost_plane_between
