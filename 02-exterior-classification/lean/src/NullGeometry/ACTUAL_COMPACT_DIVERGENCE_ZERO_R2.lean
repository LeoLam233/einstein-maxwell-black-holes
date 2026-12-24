import TOD6_PHYSICAL_AFFINE_GRAPH_GAUSS_R2

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

/-- The physical compactly supported chart divergence integrates
to zero when the chart is wholly on the interior side. The
artificial graph beyond the compact support has exactly zero flux. -/
theorem nullArea_physical_compact_divergence_integral_zero
    (g : MetricField M) (hg : SmoothTwoTensor g) (hLor : LorentzSignature g)
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    {V : SpaceTimeModel → SpaceTimeModel} {C : Set SpaceTimeModel}
    (hC : IsCompact C)
    (hReg : ∀ x ∈ C, z₀+L x ∈ (extChartAt STModel p).target)
    (hSupp : support V ⊆ C)
    (hV : ∀ x, z₀+L x ∈ (extChartAt STModel p).target → ContDiffAt ℝ 1 V x) :
    let G := nullFluxBoxMetric (coordTensor g p) z₀ L
    (∫ z, chartVolumeDensity G z * chartVectorDivergence G V z) = 0 := by
  obtain ⟨A,hA⟩ := hC.exists_bound_of_continuousOn (axisRead 0).continuous.continuousOn
  let c := A + 1
  let b := fun _ : SpaceModel => c
  let J := fluxBoxFrame 1 (by norm_num)
  let G := nullFluxBoxMetric (coordTensor g p) z₀ L
  have hLip : LipschitzWith 0 b := LipschitzWith.const c
  have hSide (z : SpaceTimeModel) (hz : z ∈ C) : z ∈ (univ : Set SpaceTimeModel) ↔
      z 0 < b (nullAreaGraphProjection z) := by
    have hh : z 0 ≤ A := (le_abs_self _).trans (hA z hz)
    exact ⟨fun _ => by change z 0 < A+1; linarith only [hh],fun _ => mem_univ _⟩
  have hg' := nullArea_physical_affine_graphGauss g hg hLor p z₀ L hLip
    (b₀:=c) (b₁:=c) (fun _ => ⟨le_rfl,le_rfl⟩) hC MeasurableSet.univ hReg hSupp hV hSide
  have hGraph (y : SpaceModel) : V (J (b y,y)) = 0 := by
    by_contra h
    have hp := (hSide _ (hSupp h)).mp (mem_univ _)
    change (J (b y,y)) 0 < c at hp
    rw [(nullArea_fluxBoxFrame_one_coords (b y) y).1] at hp
    exact lt_irrefl c hp
  let X := fun y : SpaceModel => J (b y,y)
  have hV0 : (fun y => J.symm (V (X y))) = 0 := by
    funext y
    change J.symm (V (J (b y,y))) = 0
    rw [hGraph,map_zero]
  change (∫ z in univ, chartVolumeDensity G z * chartVectorDivergence G V z) =
    ∫ y, nullAreaGraphFluxDensity b (chartVolumeDensity G ∘ X) (fun y => J.symm (V (X y))) y at hg'
  have hZ : (fun y => nullAreaGraphFluxDensity b (chartVolumeDensity G ∘ X)
      (fun y => J.symm (V (X y))) y) = 0 := by
    rw [hV0]
    funext y
    simp [nullAreaGraphFluxDensity]
  rw [hZ] at hg'
  change (∫ z in univ, chartVolumeDensity G z * chartVectorDivergence G V z) = ∫ _, (0:ℝ) at hg'
  simpa only [setIntegral_univ,integral_zero] using hg' 

end
end EMClassification
#print axioms EMClassification.nullArea_physical_compact_divergence_integral_zero
