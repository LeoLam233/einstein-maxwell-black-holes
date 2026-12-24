import TOD6_LORENTZ_TWO_METRIC_SCREEN

namespace EMClassification.LorentzBoost
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Once the source/target timelike-spacelike planes have been read
from this very isometry, its growing null direction and its
orthogonal screen give the exact inverse compression. -/
theorem inverse_boost_screen_parameter
    (B C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (A : E ≃ₗ[ℝ] E) (hA : ∀ x y, C (A x) (A y) = B x y)
    (e e' m n : E) (γ σ : ℝ) (hg : 1 ≤ γ) (hs : 0 ≤ σ)
    (h : γ^2-σ^2 = 1)
    (hE : A e = γ • e' + σ • n) (hM : A m = σ • e' + γ • n)
    (u v : E) (k a b : ℝ) :
    A.symm (k • (e'+n) + a • A u + b • A v) =
      ((γ+σ)⁻¹*k) • (e+m) + a • u + b • v := by
  have hinv := (positive_null_eigenvalue γ σ hg hs h).2
  obtain ⟨he,hn,_⟩ := screen_of_boost_plane_between B C A hA e e' m n γ σ h hE hM
  rw [map_add,map_add,map_smul,map_add,he,hn,map_smul,map_smul,
    A.symm_apply_apply,A.symm_apply_apply,←hinv]
  module

end
end EMClassification.LorentzBoost
#print axioms EMClassification.LorentzBoost.inverse_boost_screen_parameter

