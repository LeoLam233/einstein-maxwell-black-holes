import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
import TOD6_HORIZON_GENERATOR_ACTUAL_FIXED_LINE_BARRIER_COMMUNICATION
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem the_true_radical_screen_metric_time_derivative_vanishes_from_the_actual_covariant_acceleration_pairing_without_assuming_a_surjective_old_graph_parameterization
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G:Cov2) (j:E→SpaceTimeModel) (x w v:E) (hg:MetricJetAt G (j x)) (det:(G (j x)).det≠0)
    (sym:∀ a b,chartB G (j x) a b=chartB G (j x) b a) (smooth:ContDiffAt ℝ (1+1) j x)
    (rad:∀ᶠ y in 𝓝 x,∀a:E,immersionMetric G j y w a=0)
    (paired:chartB G (j x) (fderiv ℝ j x w) (immersionA G j x v)=0):
    fderiv ℝ (fun y:E=>immersionMetric G j y v v) x w=0:=by
  have flat:(fun y:E=>immersionMetric G j y w v)=ᶠ[𝓝 x] (fun _:E=>(0:ℝ)):=rad.mono fun _ h=>h v
  have constJ:HasFDerivAt (fun _:E=>(0:ℝ)) (0:E→L[ℝ]ℝ) x:=hasFDerivAt_const _ _
  have dj:HasFDerivAt (fun y:E=>immersionMetric G j y w v) (0:E→L[ℝ]ℝ) x:=constJ.congr_of_eventuallyEq flat
  have dz:immersionDM G j x v w v=0:=congrArg (fun L:E→L[ℝ]ℝ=>L v) dj.fderiv
  have eq:=immersionA_koszul hg det sym smooth w v
  rw [paired,dz] at eq
  change immersionDM G j x w v v=0
  linarith
end
end EMClassification
#print axioms EMClassification.the_true_radical_screen_metric_time_derivative_vanishes_from_the_actual_covariant_acceleration_pairing_without_assuming_a_surjective_old_graph_parameterization
