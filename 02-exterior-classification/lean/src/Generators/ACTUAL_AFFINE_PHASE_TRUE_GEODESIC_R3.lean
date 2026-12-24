import TOD6_HORIZON_PHYSICAL_AFFINE_CONNECTION_COVARIANT_R5
import GEODESIC_ACTUAL_AFFINE_TIME_SCALE

open Set Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

def horizonActualAffinePhase (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (q : GeodesicState) : GeodesicState := (z₀+L q.1,L q.2)

theorem horizon_actual_affine_phase_true_geodesic
    (G : Cov2) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (O : Set SpaceTimeModel) (A : Set ℝ)
    (q : ℝ → GeodesicState)
    (hSym : ∀ z i j, G z i j = G z j i)
    (hq : TrueGeodesicArc (nullFluxBoxMetric G z₀ L)
      ((fun y => z₀+L y) ⁻¹' O) q A)
    (hData : ∀ t ∈ A, MetricJetAt G (z₀+L (q t).1) ∧
      (G (z₀+L (q t).1)).det < 0 ∧
      MetricJetAt (nullFluxBoxMetric G z₀ L) (q t).1 ∧
      ∀ u v, chartB G (z₀+L (q t).1) u v = chartB G (z₀+L (q t).1) v u) :
    TrueGeodesicArc G O (horizonActualAffinePhase z₀ L ∘ q) A := by
  intro t ht
  obtain ⟨hG,hDet,hGa,hB⟩ := hData t ht
  have hGauss := horizon_affine_metric_connection_slots G z₀ (q t).1 L hSym hB
    hG hDet hGa (q t).2 (q t).2
  have h₁ := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hq.position_jet ht)
  have h₂ := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hq.velocity_jet ht)
  change HasDerivAt (fun t => L (q t).2)
    (L ((geodesicField (nullFluxBoxMetric G z₀ L) ((q t).1,(q t).2)).2)) t at h₂
  rw [chartGamma_geodesic,map_neg,hGauss,← chartGamma_geodesic] at h₂
  exact ⟨(hq t ht).1,(h₁.const_add z₀).prodMk h₂⟩

end
end EMClassification
#print axioms EMClassification.horizon_actual_affine_phase_true_geodesic