import STATIONARY_TRUE_CHART_PAIRING_R3
import STATIONARY_WRITTEN_CHART_CORE_R3

open scoped Manifold

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- Genuine physical pullback pairing along an actual chart-parameter path;
only the first pushed tangent still needs its joint derivative continuity.
The second slot is the original `ContinuousDirection` unchanged. -/
theorem physicalPairing_continuousOn_of_chart_direction
    (g : MetricField M) (hg : SmoothTwoTensor g)
    (V : (x : M) → TVec x) (hV : ContinuousDirection V)
    (p : M) (z : ℝ → SpaceTimeModel) (s : Set ℝ)
    (hz : ContinuousOn z s) (hmap : Set.MapsTo z s (extChartAt STModel p).target)
    (W : (t : ℝ) → TVec ((extChartAt STModel p).symm (z t)))
    (hW : let e := extChartAt STModel p;
      ContinuousOn (fun t => mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e (e.symm (z t)) (W t)) s) :
    let e := extChartAt STModel p
    ContinuousOn (fun t => g (e.symm (z t)) (W t) (V (e.symm (z t)))) s := by
  let e := extChartAt STModel p
  let wc := fun t : ℝ => mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e (e.symm (z t)) (W t)
  let vc := fun t : ℝ => mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e (e.symm (z t))
    (V (e.symm (z t)))
  have hvc : ContinuousOn vc s := (hV p).comp hz hmap
  refine (actualChartPairing_continuousOn g hg p z wc vc s hz hmap hW hvc).congr ?_
  intro t ht
  exact (physicalPairing_inverse_chart g p (z t) (hmap ht) (W t) (V (e.symm (z t)))).symm

end EMClassification

#print axioms EMClassification.physicalPairing_continuousOn_of_chart_direction
