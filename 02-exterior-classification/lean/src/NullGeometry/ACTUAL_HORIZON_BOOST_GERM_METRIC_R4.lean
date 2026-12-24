import TOD6_ACTUAL_HORIZON_BOOST_EXP_EQUIVARIANCE_R3
import TOD6_ACTUAL_EXP_EQUIVARIANCE_METRIC_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The parameterized exponential surfaces have equal full pulled-back
metrics on an actual common parameter germ, before taking any limit. -/
theorem actual_horizon_boost_germ_metric (p : M) (t : ℝ)
    {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hO : O ⊆ (extChartAt STModel p).target)
    (hChart : H.flow.eval t p ∈ (extChartAt STModel p).source)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hL : L.toContinuousLinearMap = fderiv ℝ (H.stationWrite t p p) (extChartAt STModel p p))
    (K U V K' U' V' : SpaceTimeModel) (c : ℝ)
    (hUV : ∀ k a b : ℝ, L.symm (k • K'+a • U'+b • V') = (c*k) • K+a • U+b • V)
    (x : SpaceModel) :
    let e := extChartAt STModel p
    let w := e (H.flow.eval t p)
    let P := horizonScreenParameterCLM (c • K) U V
    let P' := horizonScreenParameterCLM K' U' V'
    (∀ᶠ y in 𝓝 x, (e p,P y) ∈ A.domain ∧ (w,P' y) ∈ A.domain) →
    ∀ a b, immersionMetric (coordTensor H.g p) (fun y => A.exp (w,P' y)) x a b =
      immersionMetric (coordTensor H.g p) (fun y => A.exp (e p,P y)) x a b := by
  dsimp only
  intro hDom
  let e := extChartAt STModel p
  let w := e (H.flow.eval t p)
  let P := horizonScreenParameterCLM (c • K) U V
  let P' := horizonScreenParameterCLM K' U' V'
  let u := fun y => ((e p,P y) : GeodesicState)
  let v := fun y => ((w,P' y) : GeodesicState)
  have hu : DifferentiableAt ℝ u x :=
    ((hasFDerivAt_const (e p) x).prodMk P.hasFDerivAt).differentiableAt
  apply H.actual_exp_equivariance_induced_metric p t A hO u v hu
  filter_upwards [hDom] with y hy
  refine ⟨hy.1,hy.2,?_⟩
  apply H.actual_horizon_boost_parameter_phase p t hChart L hL
  simp only [P',P,horizonScreenParameterCLM_read,smul_smul,mul_comm (y 0) c]
  exact hUV (y 0) (y 1) (y 2)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_boost_germ_metric
