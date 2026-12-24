import TOD6_ACTUAL_EXP_EQUIVARIANCE_GERM
import TOD6_ACTUAL_HORIZON_BOOST_PARAMETER_PHASE
import TOD6_HORIZON_SCREEN_PARAMETER_COMPRESS_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
open GeodesicPath
variable (H : ClassificationInput (M:=M) (S:=S))

/-- For each true returning index, the exact inverse boost acts on
the entire actual parameter germ of the geodesic exponential. -/
theorem actual_horizon_boost_exp_equivariance (p : M) (t : ℝ)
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
    let P := horizonScreenParameterCLM K U V
    let P' := horizonScreenParameterCLM K' U' V'
    let R := horizonScreenCompression c
    (∀ᶠ y in 𝓝 x, (e p,P (R y)) ∈ A.domain ∧ (w,P' y) ∈ A.domain) →
    (fun y => A.exp (w,P' y)) =ᶠ[𝓝 x]
      H.stationWrite t p p ∘ (fun y => A.exp (e p,P y)) ∘ R := by
  dsimp only
  intro hDom
  let e := extChartAt STModel p
  let w := e (H.flow.eval t p)
  let P := horizonScreenParameterCLM K U V
  let P' := horizonScreenParameterCLM K' U' V'
  let R := horizonScreenCompression c
  let u := fun y => ((e p,P (R y)) : GeodesicState)
  let v := fun y => ((w,P' y) : GeodesicState)
  apply H.actual_exp_written_equivariance_germ p t A hO u v
  filter_upwards [hDom] with y hy
  refine ⟨hy.1,hy.2,?_⟩
  apply H.actual_horizon_boost_parameter_phase p t hChart L hL
  rw [horizonScreenParameterCLM_read,horizon_screen_parameter_after_compression]
  exact hUV _ _ _

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_boost_exp_equivariance

