import TOD6_HORIZON_GENERATOR_FRAME_COVECTOR_CONSTRAINT_R2

open Set Function Filter
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

def horizonGeneratorFrameVelocity (G : Cov2)
    (L : SpaceTimeModel → SpaceTimeModel)
    (lam : SpaceTimeModel → SpaceTimeModel →L[ℝ] ℝ)
    (x E : SpaceTimeModel) : SpaceTimeModel :=
  -(horizonGeneratorCovectorDerivative G lam x (L x) E) • L x -
    chartGamma G x (L x) E

def horizonGeneratorFrameAutonomous (G : Cov2)
    (L : SpaceTimeModel → SpaceTimeModel)
    (lam : SpaceTimeModel → SpaceTimeModel →L[ℝ] ℝ)
    (q : SpaceTimeModel × (SpaceTimeModel × SpaceTimeModel)) :
    SpaceTimeModel × (SpaceTimeModel × SpaceTimeModel) :=
  (L q.1,(horizonGeneratorFrameVelocity G L lam q.1 q.2.1,
    horizonGeneratorFrameVelocity G L lam q.1 q.2.2))

theorem horizon_generator_frame_autonomous_smooth_at
    (G : Cov2) (L : SpaceTimeModel → SpaceTimeModel)
    (lam : SpaceTimeModel → SpaceTimeModel →L[ℝ] ℝ)
    (q : SpaceTimeModel × (SpaceTimeModel × SpaceTimeModel))
    (hL : ContDiffAt ℝ ∞ L q.1) (hlam : ContDiffAt ℝ ∞ lam q.1)
    (hΓ : ContDiffAt ℝ ∞ (chartGamma G) q.1) :
    ContDiffAt ℝ ∞ (horizonGeneratorFrameAutonomous G L lam) q := by
  have h₁ := hL.comp q contDiffAt_fst
  have h₂ := hlam.comp q contDiffAt_fst
  have h₃ := ((hlam.fderiv_right (by simp)).comp q contDiffAt_fst).clm_apply h₁
  have h₄ := (hΓ.comp q contDiffAt_fst).clm_apply h₁
  have hV {E : (SpaceTimeModel × (SpaceTimeModel × SpaceTimeModel)) → SpaceTimeModel}
      (hE : ContDiffAt ℝ ∞ E q) :
      ContDiffAt ℝ ∞ (fun x => horizonGeneratorFrameVelocity G L lam x.1 (E x)) q := by
    have hC := h₄.clm_apply hE
    exact (((h₃.clm_apply hE).sub (h₂.clm_apply hC)).neg.smul h₁).sub hC
  exact h₁.prodMk ((hV contDiffAt_snd.fst).prodMk (hV contDiffAt_snd.snd))

theorem horizon_generator_frame_autonomous_reads_covariant
    (G : Cov2) (L : SpaceTimeModel → SpaceTimeModel)
    (lam : SpaceTimeModel → SpaceTimeModel →L[ℝ] ℝ)
    (γ E₁ E₂ : ℝ → SpaceTimeModel) (s : ℝ)
    (h : HasDerivAt (fun t => (γ t,(E₁ t,E₂ t)))
      (horizonGeneratorFrameAutonomous G L lam (γ s,(E₁ s,E₂ s))) s) :
    HasDerivAt γ (L (γ s)) s ∧
    (deriv E₁ s + chartGamma G (γ s) (L (γ s)) (E₁ s) =
      -(horizonGeneratorCovectorDerivative G lam (γ s) (L (γ s)) (E₁ s)) • L (γ s)) ∧
    (deriv E₂ s + chartGamma G (γ s) (L (γ s)) (E₂ s) =
      -(horizonGeneratorCovectorDerivative G lam (γ s) (L (γ s)) (E₂ s)) • L (γ s)) := by
  have he₁ : HasDerivAt E₁ (horizonGeneratorFrameVelocity G L lam (γ s) (E₁ s)) s := h.snd.fst
  have he₂ : HasDerivAt E₂ (horizonGeneratorFrameVelocity G L lam (γ s) (E₂ s)) s := h.snd.snd
  exact ⟨h.fst,by rw [he₁.deriv]; exact sub_add_cancel _ _,
    by rw [he₂.deriv]; exact sub_add_cancel _ _⟩

end
end EMClassification
#print axioms EMClassification.horizon_generator_frame_autonomous_smooth_at
#print axioms EMClassification.horizon_generator_frame_autonomous_reads_covariant