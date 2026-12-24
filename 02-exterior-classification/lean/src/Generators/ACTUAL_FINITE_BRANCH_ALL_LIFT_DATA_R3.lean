import TOD6_HORIZON_GENERATOR_ACTUAL_FINITE_LIFT_BUFFERED_ATLAS_R4
import TOD6_HORIZON_GENERATOR_ACTUAL_FINITE_TUBE_POINTWISE_PAYS_PATH_JETS_R5
import TOD6_HORIZON_GENERATOR_ACTUAL_POSITIVE_TUBE_ATLAS_R4

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {M S B : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B] [FiniteDimensional ℝ B]
local notation "Q" => (ℝ × (B × ℝ))

/-- The finite affine branch consumes genuine pointwise tube slots and
the actual finite buffered atlas. The path derivatives, length
control and local inverse lift are all produced, never additional
geometric assumptions. -/
theorem ClassificationInput.original_finite_affine_branch_from_physical_slots_and_atlas
    (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (hx : H.R < ‖x‖)
    (κ : ℝ → ℝ) (hκ : Continuous κ)
    (K T rb rr C lower amin amax : ℝ)
    (hK : 0 ≤ K) (hκBound : ∀ s ≥ (0:ℝ), κ s ≤ K)
    (hT : 0 < T) (hb : 0 < rb) (hr : 0 < rr)
    (hClock : ∀ s ≥ (0:ℝ), horizonGeneratorAffineClock κ s ≤ T)
    (Ψ : Q → M)
    (hΨ : ContinuousOn Ψ {q | ‖q.2.1‖ ≤ rb ∧ q.2.2 ∈ Icc (-rr) rr})
    (hSheet : ∀ q : Q, ‖q.2.1‖ < rb → q.2.2 = 0 → Ψ q ∉ H.outside)
    (hLine : ∀ q ∈ horizonGeneratorPositiveTube B rb rr, ∀ s : ℝ,
      Ψ q ≠ H.flow.eval s (H.selectedEnd.ι x))
    (hIn : MapsTo Ψ (horizonGeneratorPositiveTube B rb rr) H.outside)
    (hDim : Module.finrank ℝ Q = Module.finrank ℝ SpaceTimeModel)
    (ha : 0 < amin) (ha' : 0 < amax) (hC : 0 ≤ C) (hLower : 0 < lower)
    (hData : ∀ q ∈ horizonGeneratorPositiveTube B rb rr,
      Nonempty (H.FinitePhysicalTubePoint Ψ κ C lower amin amax q))
    {ι : Type*} [Fintype ι] (j : ι → M) (W : ι → Set M)
    (hKClosed : ∀ i, IsClosed (W i)) (hBuf : ∀ i, W i ⊆ (extChartAt STModel (j i)).source)
    (hContinuous : ∀ y ∈ horizonGeneratorPositiveTube B rb rr, ContinuousAt Ψ y)
    (hSmooth : ∀ p y, Ψ y ∈ (extChartAt STModel p).source →
      y ∈ horizonGeneratorPositiveTube B rb rr →
      ContDiffAt ℝ (1+1) ((extChartAt STModel p) ∘ Ψ) y)
    (d : ℝ) (hd : 0 < d)
    (hAtlas : ∀ y ∈ horizonGeneratorPositiveTube B rb rr, ∃ i, Ψ y ∈ W i ∧
      ∀ v : Q, d*‖v‖ ≤ ‖fderiv ℝ ((extChartAt STModel (j i)) ∘ Ψ) y v‖) :
    False := by
  let C₀ := (C + C^2 / (lower / 2)) / (2*amin)
  let c₀ := lower / (4*amax)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  apply H.original_finite_affine_physical_tube_impossible x hx κ hκ K C₀ c₀ T rb rr
    hK hκBound hC₀ hc₀ hT hb hr hClock Ψ hΨ hSheet hLine hIn
  · apply horizon_positive_tube_atlas_from_original_written_jets Ψ rb rr hDim
    intro q hq
    obtain ⟨geom⟩ := hData q hq
    exact ⟨geom.p,(hContinuous _ hq).eventually ((isOpen_extChartAt_source geom.p).eventually_mem geom.source),
      geom.smooth,geom.injective⟩
  · intro p q P a f haF hf he
    exact H.finite_physical_tube_pointwise_geometry_yields_original_path_jets Ψ κ rb rr C lower
      amin amax hDim ha hC hLower hData P f haF hf he
  · intro p q P a f haF hf he
    exact H.original_finite_lift_cofinal_from_buffered_physical_atlas Ψ rb rr hDim P f haF hf he
      j W hKClosed hBuf hContinuous hSmooth d hd hAtlas

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_finite_affine_branch_from_physical_slots_and_atlas