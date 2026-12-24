import TOD6_WEIGHTED_GRAPH_DENSITY_READ_R2
import TOD6_ACTUAL_WEIGHTED_COMPONENT_R2
import NULL_AREA_GRAPH_FLUX_INTEGRABLE_GLOBAL_R2
import NULL_AREA_ACTUAL_BEAM_BOX_HIT_COORDS

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

/-- Physical graph flux is absolutely integrable. Only the
weighted components need be continuous across the compact support;
the metric is not assumed smooth outside the real chart. -/
theorem nullArea_actual_physical_graphFlux_integrable
    (g : MetricField M) (hg : SmoothTwoTensor g) (hLor : LorentzSignature g)
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    {V : SpaceTimeModel → SpaceTimeModel} {C : Set SpaceTimeModel}
    (hC : IsCompact C) (hS : support V ⊆ C)
    (hReg : ∀ z ∈ C, z₀+L z ∈ (extChartAt STModel p).target)
    (hV : ∀ z, z₀+L z ∈ (extChartAt STModel p).target → ContDiffAt ℝ 1 V z)
    {b : SpaceModel → ℝ} {K : NNReal} (hb : LipschitzWith K b) :
    let G := nullFluxBoxMetric (coordTensor g p) z₀ L
    let J := fluxBoxFrame 1 (by norm_num)
    let X := fun x : SpaceModel => J (b x,x)
    Integrable (nullAreaGraphFluxDensity b (chartVolumeDensity G ∘ X) (fun x => J.symm (V (X x)))) := by
  let G := nullFluxBoxMetric (coordTensor g p) z₀ L
  let ρ := chartVolumeDensity G
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun x : SpaceModel => J (b x,x)
  let W := fun i : Ix4 => fun z => ρ z * V z i
  let V' := fun x : SpaceModel => (W 0 (X x),WithLp.toLp 2 (fun j : Fin 3 => W j.succ (X x)))
  let B := nullAreaGraphProjection '' C
  have hw (i : Ix4) := nullArea_actual_weightedComponent_compact g hg hLor p z₀ L hC hS hReg hV i
  have hX : Continuous X := J.continuous.comp (hb.continuous.prodMk continuous_id)
  have hV' : Continuous V' := ((hw 0).1.continuous.comp hX).prodMk
    (PiLp.continuous_toLp 2 _ |>.comp (continuous_pi fun j => (hw j.succ).1.continuous.comp hX))
  have hOff (x : SpaceModel) (hx : x ∉ B) : V' x = 0 := by
    have hx' : X x ∉ C := fun h => hx ⟨X x,h,(nullArea_fluxBoxFrame_one_coords (b x) x).2⟩
    have hv : V (X x) = 0 := by by_contra h; exact hx' (hS h)
    refine Prod.ext ?_ ?_
    · change W 0 (X x) = 0
      simp only [W,hv,PiLp.zero_apply,mul_zero]
    · ext j
      change W j.succ (X x) = 0
      simp only [W,hv,PiLp.zero_apply,mul_zero]
  have hi := nullArea_graphFlux_integrable_of_compact_support (hC.image nullAreaGraphProjection.continuous)
    b 1 V' hb continuous_const hV' hOff
  exact hi.congr (Eventually.of_forall (nullArea_weighted_graphDensity_read b ρ V))

end
end EMClassification
#print axioms EMClassification.nullArea_actual_physical_graphFlux_integrable
