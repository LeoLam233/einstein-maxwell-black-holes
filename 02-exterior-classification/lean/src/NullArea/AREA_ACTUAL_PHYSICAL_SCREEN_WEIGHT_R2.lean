import RAY_ACTUAL_GRAM_NONNEG_R3
import NULL_AREA_PAST_RAY_VERTICAL_SIGN_R5
import GEODESIC_ACTUAL_NORMAL_STATION

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- The actual past affine tangent has strictly positive pairing with
the actual future graph vertical, and its two transverse label slots
have a nonnegative screen Gram determinant. No null-frame or graph
positivity proxy is used. -/
theorem nullArea_chart_physical_screen_weight (g : MetricField M) (L : LorentzSignature g)
    (V : (x : M) → TVec x) (p y : M) (hy : y ∈ (extChartAt STModel p).source)
    (hV : g y (V y) (V y) < 0) {k : TVec y} (hk : FutureCausal g V y k)
    (u j l : SpaceTimeModel) (hu : FutureTimelike g V y (chartBackward p y u)) :
    let B := chartB (coordTensor g p) (extChartAt STModel p y)
    let K := -chartForward p y k
    B K j = 0 → B K l = 0 →
      0 < B u K ∧ 0 ≤ rayGramDet (B j j) (B j l) (B l l) := by
  let B := chartB (coordTensor g p) (extChartAt STModel p y)
  let K := -chartForward p y k
  change B K j = 0 → B K l = 0 → _
  intro hj hl
  have hread (a b : SpaceTimeModel) : B a b = g y (chartBackward p y a) (chartBackward p y b) :=
    chartB_read_at_source g p y hy a b
  have hback : chartBackward p y K = -k := by
    change chartBackward p y (-chartForward p y k) = _
    rw [map_neg,chartBackward_forward p y hy]
  have hGsym (a b : SpaceTimeModel) : B a b = B b a := by
    rw [hread,hread]
    exact actualMetric_symmetry g L y _ _
  have hneg := actualFutureCausal_pair_timelike_negative g L V y hV hk hu
  refine ⟨?_,rayGramDet_of_nullPerp_nonneg B K j l ?_ (hGsym l j) hj hl⟩
  · rw [hread,hback,map_neg,actualMetric_symmetry g L y (chartBackward p y u) k]
    exact neg_pos.mpr hneg
  · intro w hw
    rw [hread,hback,map_neg,neg_apply,neg_eq_zero] at hw
    rw [hread]
    have hk₀ : k ≠ 0 := by
      intro h
      have hp := hk.2
      simp [h] at hp
    exact actualLorentz_causalPerp_nonnegative g L y k (chartBackward p y w) hk₀ hk.1 hw

end
end EMClassification
#print axioms EMClassification.nullArea_chart_physical_screen_weight
