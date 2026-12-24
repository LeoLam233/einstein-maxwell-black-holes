import RAY_ACTUAL_LINEAR_SPRAY

open Set Function
namespace EMClassification
noncomputable section

/-- The actual screen launch has radical Jacobi initial data. The
derivative in the generator direction is exactly the one supplied by the
moving frame equation and the ambient connection's torsion-free identity. -/
theorem horizon_generator_radial_screen_launch_initial_jet
    (G : Cov2) {γ E₁ E₂ : ℝ → SpaceTimeModel} {K d₁ d₂ : SpaceTimeModel}
    (b₁ b₂ κ₁ κ₂ : ℝ)
    (hγ : HasDerivAt γ K 0)
    (hE₁ : HasDerivAt E₁ d₁ 0) (hE₂ : HasDerivAt E₂ d₂ 0)
    (hM : MetricConnectionAt G (γ 0))
    (h₁ : d₁+chartGamma G (γ 0) K (E₁ 0) = κ₁ • K)
    (h₂ : d₂+chartGamma G (γ 0) K (E₂ 0) = κ₂ • K) :
    let l := fun t => (γ t,b₁ • E₁ t+b₂ • E₂ t)
    let w := (K,b₁ • d₁+b₂ • d₂)
    HasDerivAt l w 0 ∧ w.1 = K ∧ covVariation G (l 0) w = (b₁*κ₁+b₂*κ₂) • K := by
  dsimp only
  refine ⟨hγ.prodMk ((hE₁.const_smul b₁).add (hE₂.const_smul b₂)),rfl,?_⟩
  unfold covVariation
  rw [hM.torsion (b₁ • E₁ 0+b₂ • E₂ 0) K,map_add,map_smul,map_smul,add_smul,← smul_smul,← smul_smul,← h₁,← h₂]
  simp only [smul_add]
  abel

end
end EMClassification
#print axioms EMClassification.horizon_generator_radial_screen_launch_initial_jet