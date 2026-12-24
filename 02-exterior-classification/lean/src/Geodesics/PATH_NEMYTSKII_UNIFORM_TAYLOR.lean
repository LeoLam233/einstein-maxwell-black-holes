import GEODESIC_ACTUAL_PATH_OPERATORS_R4
import Mathlib.Analysis.Calculus.FDeriv.Basic

open Set Filter
open scoped Topology
namespace EMClassification.GeodesicPath

variable {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def pathPostcompose (φ : E → F) (hφ : Continuous φ) (u : C(K,E)) : C(K,F) :=
  ⟨φ ∘ u,hφ.comp u.continuous⟩

/-- A uniform Taylor estimate along the same compact time box is exactly
enough for the Fréchet derivative in path sup norm. Applying this also
to the derivative field supplies the second, path-space derivative. -/
theorem pathPostcompose_hasFDerivAt_of_uniformTaylor
    (φ : E → F) (hφ : Continuous φ) (u : C(K,E)) (dφ : C(K,E →L[ℝ] F))
    (hTaylor : ∀ ε > 0, ∃ δ > 0, ∀ t (v : E), ‖v‖ < δ →
      ‖φ (u t+v)-φ (u t)-dφ t v‖ ≤ ε*‖v‖) :
    HasFDerivAt (pathPostcompose φ hφ) (pointwiseAction dφ) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := hTaylor ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : C(K,E)) hδ] with v hv
  have hvδ : ‖v‖ < δ := by simpa only [Metric.mem_ball,dist_zero_right] using hv
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg v))).mpr
  intro t
  change ‖φ (u t+v t)-φ (u t)-pointwiseAction dφ v t‖ ≤ ε*‖v‖
  rw [pointwiseAction_apply]
  exact (h t (v t) ((v.norm_coe_le_norm t).trans_lt hvδ)).trans
    (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm t) hε.le)

end EMClassification.GeodesicPath

#print axioms EMClassification.GeodesicPath.pathPostcompose_hasFDerivAt_of_uniformTaylor
