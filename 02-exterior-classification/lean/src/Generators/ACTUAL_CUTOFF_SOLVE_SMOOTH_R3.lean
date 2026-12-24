import TOD6_HORIZON_GENERATOR_PHASE_LOCAL_SOLVE_SMOOTH_R4
import GEODESIC_ACTUAL_WRITTEN_SPRAY_REGULARITY
import GEODESIC_ACTUAL_PHASE_LOCAL_SOLVE_FIXED_BOX
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open Set Filter
open scoped Topology ContDiff Manifold
namespace EMClassification

theorem actualWrittenGeodesicField_cutoff_localSolve_smooth
    {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel 1 M]
    (g : MetricField M) (hg : SmoothTwoTensor g) (hL : LorentzSignature g)
    (p : M) (z : SpaceTimeModel)
    (b : ContDiffBump ((z,0) : GeodesicState))
    (hb : Metric.closedBall ((z,0) : GeodesicState) b.rOut ⊆
      (Prod.fst : GeodesicState → SpaceTimeModel) ⁻¹' (extChartAt STModel p).target) :
    ∃ f : GeodesicState → GeodesicState, ∃ hf : ContDiff ℝ ∞ f,
      (∀ x ∈ Metric.closedBall ((z,0) : GeodesicState) b.rIn,
        f x = geodesicField (coordTensor g p) x) ∧
      ∃ (T : ℝ) (hT : 0 < T) (U : Set GeodesicState), IsOpen U ∧ (z,0) ∈ U ∧
      ∃ sol : GeodesicState → C(GeodesicPath.TimeBox T,GeodesicState),
        sol (z,0) = ContinuousMap.const _ (z,0) ∧ (∀ x ∈ U, ContDiffAt ℝ ∞ sol x) ∧
        ∀ x ∈ U, sol x = ContinuousMap.const _ x +
          GeodesicPath.pathPrimitiveCLM T hT.le (GeodesicPath.pathPostcompose f hf.continuous (sol x)) := by
  let P : GeodesicState := (z,0)
  let D := (Prod.fst : GeodesicState → SpaceTimeModel) ⁻¹' (extChartAt STModel p).target
  let F := geodesicField (coordTensor g p)
  let f (x : GeodesicState) := b x • F x
  have hD : IsOpen D := (isOpen_extChartAt_target p).preimage continuous_fst
  have hF : ContDiffOn ℝ ∞ F D := actualWrittenGeodesicField_contDiffOn g hg hL p
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ D
    · exact b.contDiff.contDiffAt.smul (hF.contDiffAt (hD.mem_nhds hx))
    · have hball : x ∉ Metric.closedBall P b.rOut := fun h => hx (hb h)
      apply (contDiffAt_const (c := (0 : GeodesicState))).congr_of_eventuallyEq
      have hclos : IsClosed (Metric.closedBall P b.rOut) := isClosed_le (continuous_id.dist continuous_const) continuous_const
      filter_upwards [hclos.isOpen_compl.mem_nhds hball] with y hy
      have hdist : b.rOut ≤ dist y P := le_of_lt (lt_of_not_ge (fun h =>
        hy (Metric.mem_closedBall.mpr h)))
      change b y • F y = 0
      rw [b.zero_of_le_dist hdist,zero_smul]
  have heq (x : GeodesicState) (hx : x ∈ Metric.closedBall P b.rIn) : f x = F x := by
    change b x • F x = F x
    rw [b.one_of_mem_closedBall hx,one_smul]
  have hp0 : f P = 0 := (heq P (Metric.mem_closedBall.mpr (by simpa only [dist_self] using b.rIn_pos.le))).trans
    (geodesicField_zero (coordTensor g p) z)
  exact ⟨f,hf,heq,GeodesicPath.actualGeodesicPhase_localSolve_fixedBox_smooth f hf P hp0⟩

end EMClassification
#print axioms EMClassification.actualWrittenGeodesicField_cutoff_localSolve_smooth
