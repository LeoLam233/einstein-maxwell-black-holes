import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_PHYSICAL_FIRST_SCREEN_CLOCK_DIFFERENTIATES_INTO_ITS_ACTUAL_PARALLEL_GENERATOR_FROM_ONE_TRUE_RADIAL_EIGENLINE_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_SCREEN_CLOCK_FROM_FRAME_LAW_R3
open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 2000000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
/-- The incoming Jacobi jet is itself read from the given original
screen-frame ODE. Only its two longitudinal frame coefficients remain
here, not an independent assumption on the variational Jacobi field. -/
theorem ClassificationInput.other_end_actual_true_frame_clock_gives_physical_exp_derivative_from_its_original_screen_ODE
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (z o:SpaceTimeModel) (L:SpaceTimeModel≃L[ℝ]SpaceTimeModel) :
    let e:=extChartAt STModel p
    let G:=nullFluxBoxMetric (coordTensor H.g p) z L
    let O:=(fun w:SpaceTimeModel => z+L w) ⁻¹' e.target
    ∀ A:ActualChartIVP G O o,∀ γ E₁ E₂:ℝ→SpaceTimeModel,∀ β₁ β₂:ℝ,∀ d₁ d₂:SpaceTimeModel,∀ κ₁ κ₂:ℝ,
      let l:=fun s:ℝ => (γ s,β₁ • E₁ s+β₂ • E₂ s)
      ∀ c:ℝ→GeodesicState,∀ K:ℝ→SpaceTimeModel,
        c 0=l 0 → l 0∈A.domain → TrueGeodesicArc G O c (Icc (0:ℝ) 1) →
        ParallelAlong G c K → K 0≠0 →
        (∀ t∈Icc (0:ℝ) 1,∃ a:ℝ,-chartR G (c t).1 (K t) (c t).2 (c t).2=a • K t) →
        HasDerivAt γ (K 0) 0 → HasDerivAt E₁ d₁ 0 → HasDerivAt E₂ d₂ 0 →
        d₁+chartGamma G (γ 0) (K 0) (E₁ 0)=κ₁ • K 0 →
        d₂+chartGamma G (γ 0) (K 0) (E₂ 0)=κ₂ • K 0 →
        ∃ a:ℝ,HasDerivAt (fun s:ℝ => e (H.actualExpBase (phaseOut p (horizonActualAffinePhase z L (l s)))))
          (a • L (K 1)) 0 := by
  dsimp only
  intro A γ E₁ E₂ β₁ β₂ d₁ d₂ κ₁ κ₂ c K hInit hDom hc hK hKn hRad hγ hE₁ hE₂ h₁ h₂
  let G:=nullFluxBoxMetric (coordTensor H.g p) z L
  let l:=fun s:ℝ => (γ s,β₁ • E₁ s+β₂ • E₂ s)
  let w:GeodesicState:=(K 0,β₁ • d₁+β₂ • d₂)
  have h₀ : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hO : z+L (γ 0)∈(extChartAt STModel p).target := by
    have h := (hc 0 h₀).1
    rw [hInit] at h
    exact h
  have hMet : MetricConnectionAt G (γ 0) := (H.actual_horizon_affine_connection_and_jet p z L hO).1
  have hI := horizon_generator_radial_screen_launch_initial_jet G β₁ β₂ κ₁ κ₂ hγ hE₁ hE₂ hMet h₁ h₂
  change HasDerivAt l w 0 ∧ w.1=K 0 ∧ covVariation G (l 0) w=(β₁*κ₁+β₂*κ₂) • K 0 at hI
  exact H.other_end_actual_true_physical_first_screen_clock_uses_its_native_radial_generator
    p z o L A l w c K hDom hI.1 hInit hc hK hKn ⟨1,hI.2.1.trans (one_smul ℝ _).symm⟩ ⟨_,hI.2.2⟩ hRad

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_true_frame_clock_gives_physical_exp_derivative_from_its_original_screen_ODE
