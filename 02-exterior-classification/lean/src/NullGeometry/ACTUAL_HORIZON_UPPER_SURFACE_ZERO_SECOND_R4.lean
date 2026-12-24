import TOD6_HORIZON_ACTUAL_COMPRESSED_NULL_SECOND_R2
import GEODESIC_ACTUAL_NORMAL_ENERGY
import GEODESIC_ACTUAL_CONNECTION_DIFFERENTIAL

open Set Filter Function
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section

theorem horizon_true_exp_parameter_c2
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP G O z) (P : SpaceModel →L[ℝ] SpaceTimeModel)
    {x : SpaceModel} (hx : (z,P x) ∈ A.domain) :
    ContDiffAt ℝ (1+1) (fun y => A.exp (z,P y)) x := by
  have hI : ContDiffAt ℝ (1+1) (fun y => ((z,P y) : GeodesicState)) x :=
    contDiffAt_const.prodMk P.contDiff.contDiffAt
  have he : ContDiffAt ℝ (1+1) A.exp (z,P x) := (A.joint_regular hx).snd
  change ContDiffAt ℝ (1+1) (A.exp ∘ fun y => ((z,P y) : GeodesicState)) x
  exact he.comp x hI

theorem horizon_true_exp_parameter_in_region
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP G O z) {v : GeodesicState} (hv : v ∈ A.domain) :
    A.exp v ∈ O := by
  rw [← A.unitArc_one hv]
  exact (A.unitArc_true hv 1 ⟨by norm_num,le_rfl⟩).1

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Supply the connection, metric jet, and differentiability in the
zero-second-form implication directly from the same original metric
and actual IVP. -/
theorem actual_horizon_upper_surface_zero_second
    (p : M) {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hO : O ⊆ (extChartAt STModel p).target)
    (U V K' U' V' : SpaceTimeModel) (x : SpaceModel) :
    let G := coordTensor H.g p
    let P := horizonScreenParameterCLM 0 U V
    let P' := horizonScreenParameterCLM K' U' V'
    let R := horizonScreenCompression 0
    let W := fun y => A.exp (z,P' y)
    let j := fun y => A.exp (z,P y)
    (z,P (R x)) ∈ A.domain → (z,P' x) ∈ A.domain →
    (∀ᶠ y in 𝓝 x, ∀ a b, immersionMetric G W y a b = immersionMetric G j y a b) →
    ∀ a b, chartB G (W x) (fderiv ℝ W x b)
      (immersionSecond G W x a (nullAreaWrittenAxis 0)) = 0 := by
  dsimp only
  intro hD hW hM
  let P := horizonScreenParameterCLM 0 U V
  let R := horizonScreenCompression 0
  let P' := horizonScreenParameterCLM K' U' V'
  have hJ : ContinuousAt (fun y => ((z,P (R y)) : GeodesicState)) x :=
    continuousAt_const.prodMk (P.continuous.continuousAt.comp R.continuous.continuousAt)
  have hEvent := hJ.tendsto.eventually (A.domain_open.mem_nhds hD)
  have hWChart := hO (horizon_true_exp_parameter_in_region A hW)
  have hJChart := hO (horizon_true_exp_parameter_in_region A hD)
  apply horizon_actual_compressed_null_second A U V _ x
    (actualMetricConnectionAt H.g H.g_smooth H.lorentz p _ hWChart)
    (actualMetricJetAt H.g H.g_smooth p _ hWChart)
    (horizon_true_exp_parameter_c2 A P' hW)
  · exact hEvent.mono (fun y hy =>
      (horizon_true_exp_parameter_c2 A P hy).differentiableAt (by decide))
  · intro a b
    exact immersionMetric_diff (j:=fun y => A.exp (z,P y)) (x:=R x) (actualMetricJetAt H.g H.g_smooth p _ hJChart)
      (horizon_true_exp_parameter_c2 A P hD) (R a) (R b)
  · exact hM

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.horizon_true_exp_parameter_c2
#print axioms EMClassification.horizon_true_exp_parameter_in_region
#print axioms EMClassification.ClassificationInput.actual_horizon_upper_surface_zero_second
