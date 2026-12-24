import TOD6_HORIZON_GENERATOR_ACTUAL_SCREEN_CLOCK_JACOBI_RADICAL_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
set_option maxRecDepth 1700
set_option maxHeartbeats 1450000

/-- Close the longitudinal Jacobi initial data from the actual two
frame equations. The derivative under test is the written physical
screen map s ↦ Exp(γ(s), b¹E₁(s)+b²E₂(s)). -/
theorem horizon_original_screen_clock_from_actual_frame
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP G O z) (hG : RegularSpray G O) (hM : RegularWrittenMetric G O)
    (hSym : ∀ x i j, G x i j = G x j i)
    (γ E₁ E₂ : ℝ → SpaceTimeModel) (b₁ b₂ : ℝ)
    (K N : ℝ → SpaceTimeModel) (R : ℝ → SpaceTimeModel →L[ℝ] SpaceTimeModel)
    (d₁ d₂ : SpaceTimeModel) (κ₁ κ₂ : ℝ)
    (hγ : HasDerivAt γ (K 0) 0)
    (hE₁ : HasDerivAt E₁ d₁ 0) (hE₂ : HasDerivAt E₂ d₂ 0)
    (h₁ : d₁+chartGamma G (γ 0) (K 0) (E₁ 0) = κ₁ • K 0)
    (h₂ : d₂+chartGamma G (γ 0) (K 0) (E₂ 0) = κ₂ • K 0) :
    let l := fun s => (γ s,b₁ • E₁ s+b₂ • E₂ s)
    let c := A.unitArc (l 0)
    (l 0 ∈ A.domain) →
    MetricConnectionAt G (γ 0) →
    ParallelAlong G c K → ParallelAlong G c N →
    (chartB G (γ 0) (N 0) (K 0) = 1) →
    (∀ t ∈ Icc (0:ℝ) 1, MetricConnectionAt G (c t).1) →
    (∀ t ∈ Icc (0:ℝ) 1, ∀ v, R t v = -chartR G (c t).1 v (c t).2 (c t).2) →
    (∀ t ∈ Icc (0:ℝ) 1, ∃ b : ℝ, R t (K t) = b • K t) →
    ContinuousOn R (Icc (0:ℝ) 1) →
    ContinuousOn (fun t => chartGamma G (c t).1 (c t).2) (Icc (0:ℝ) 1) →
    ContinuousOn (horizonRadicalTransportProjection G c K N) (Icc (0:ℝ) 1) →
    ∃ a : ℝ, HasDerivAt (fun s => A.exp (l s)) (a • K 1) 0 := by
  dsimp only
  intro hDom hMet hK hN hPair hConn hR hRad hRcont hΓ hP
  let l := fun s => (γ s,b₁ • E₁ s+b₂ • E₂ s)
  let w := (K 0,b₁ • d₁+b₂ • d₂)
  have hInit := horizon_generator_radial_screen_launch_initial_jet G b₁ b₂ κ₁ κ₂
    hγ hE₁ hE₂ hMet h₁ h₂
  change HasDerivAt l w 0 ∧ w.1 = K 0 ∧
    covVariation G (l 0) w = (b₁*κ₁+b₂*κ₂) • K 0 at hInit
  obtain ⟨hl,hW,hU⟩ := hInit
  have hJ0 : ∃ a : ℝ, w.1 = a • K 0 := ⟨1,hW.trans (one_smul ℝ (K 0)).symm⟩
  have hU0 : ∃ a : ℝ, covVariation G (l 0) w = a • K 0 := ⟨_,hU⟩
  exact horizon_original_screen_clock_jacobi_radical A hG hM hSym l w hDom hl K N R
    hK hN hPair hJ0 hU0 hConn hR hRad hRcont hΓ hP

end
end EMClassification
#print axioms EMClassification.horizon_original_screen_clock_from_actual_frame