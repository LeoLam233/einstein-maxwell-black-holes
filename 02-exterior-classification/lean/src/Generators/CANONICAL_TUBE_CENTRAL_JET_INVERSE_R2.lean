import TOD6_HORIZON_GENERATOR_CANONICAL_PHYSICAL_TUBE_TWO_LAUNCHES_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_TWO_STAGE_CENTER_JET_R2
import TOD6_HORIZON_GENERATOR_CANONICAL_TUBE_PARAMETER_COLUMNS_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The central writing has exactly the original four columns, with
no derivative of the frame entering because both radial offsets
vanish. Hence an ordinary physical null-screen frame supplies an
invertible differential of the same double exponential. -/
theorem ActualChartIVP.actual_tube_written_central_columns
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP G O z)
    {s : ℝ} (F E₁ E₂ N : OriginalGeneratorTubeParameters → SpaceTimeModel)
    {k X Y n : SpaceTimeModel}
    (hF : HasFDerivAt F
      ((ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × ℝ)).smulRight k) (s,(0,0)))
    {D₁ D₂ Dₙ : OriginalGeneratorTubeParameters →L[ℝ] SpaceTimeModel}
    (hE₁ : HasFDerivAt E₁ D₁ (s,(0,0))) (hE₂ : HasFDerivAt E₂ D₂ (s,(0,0)))
    (hN : HasFDerivAt N Dₙ (s,(0,0)))
    (hf : F (s,(0,0)) = z)
    (he₁ : E₁ (s,(0,0)) = X) (he₂ : E₂ (s,(0,0)) = Y) (hn : N (s,(0,0)) = n)
    {B : ChartBilinear} (hB : LightScreen B k X Y)
    (hSym : ∀ u v, B u v = B v u) (hk : B k k = 0)
    (hb₁ : B k n = 1) (hb₂ : B X n = 0) (hb₃ : B Y n = 0) :
    ∃ J : OriginalGeneratorTubeParameters ≃L[ℝ] SpaceTimeModel,
      HasFDerivAt (fun q => A.exp
        (A.exp (F q,q.2.1.1 • E₁ q+q.2.1.2 • E₂ q),q.2.2 • N q))
        J.toContinuousLinearMap (s,(0,0)) := by
  let R : OriginalGeneratorTubeParameters →L[ℝ] ((ℝ × ℝ) × ℝ) := ContinuousLinearMap.snd ℝ _ _
  let S : OriginalGeneratorTubeParameters →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp R
  let a : OriginalGeneratorTubeParameters →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ _ _).comp S
  let b : OriginalGeneratorTubeParameters →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ _ _).comp S
  let r : OriginalGeneratorTubeParameters →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ _ _).comp R
  have h₁ : HasFDerivAt (fun q : OriginalGeneratorTubeParameters => q.2.1.1) a (s,(0,0)) :=
    a.hasFDerivAt
  have h₂ : HasFDerivAt (fun q : OriginalGeneratorTubeParameters => q.2.1.2) b (s,(0,0)) :=
    b.hasFDerivAt
  have h₃ : HasFDerivAt (fun q : OriginalGeneratorTubeParameters => q.2.2) r (s,(0,0)) :=
    r.hasFDerivAt
  have h := A.actual_tube_two_stage_center_jet hF hE₁ hE₂ hN h₁ h₂ h₃ hf rfl rfl rfl
  obtain ⟨J,hJ⟩ := hB.actual_original_tube_parameter_columns_equiv hSym hk hb₁ hb₂ hb₃
  refine ⟨J,?_⟩
  have he : (ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × ℝ)).smulRight k +
      (a.smulRight (E₁ (s,(0,0))) + b.smulRight (E₂ (s,(0,0)))) +
        r.smulRight (N (s,(0,0))) = J.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro q
    rw [he₁,he₂,hn]
    change q.1 • k + (q.2.1.1 • X+q.2.1.2 • Y) + q.2.2 • n = J q
    rw [hJ]
    abel
  exact he ▸ h

end
end EMClassification
#print axioms EMClassification.ActualChartIVP.actual_tube_written_central_columns