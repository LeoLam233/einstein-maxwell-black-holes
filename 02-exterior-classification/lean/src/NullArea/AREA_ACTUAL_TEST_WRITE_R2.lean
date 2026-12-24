import GEODESIC_ACTUAL_STATIONARY_ISOMETRY
import RAY_ACTUAL_PHASE_JET_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A true smooth scalar test written in an actual spacetime chart
has the differentiability required for the metric wave operator. -/
theorem nullArea_actualTestWrite_smooth {φ : M → ℝ}
    (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ) (p : M) {z : SpaceTimeModel}
    (hz : z ∈ (extChartAt STModel p).target) :
    ContDiffAt ℝ (1+1) (φ ∘ (extChartAt STModel p).symm) z := by
  have hAt : ContMDiffAt STModel STModel ∞ (extChartAt STModel p).symm z :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hz)
  exact (hφ.contMDiffAt.comp z hAt).contDiffAt.of_le (by simp)

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The scalar test is unchanged throughout the actual chart
overlap, not only at its base point. -/
theorem actualTestWrite_rechart_germ (φ : M → ℝ) {p q : M} {z : SpaceTimeModel}
    (hp : z ∈ (extChartAt STModel p).target)
    (hq : (extChartAt STModel p).symm z ∈ (extChartAt STModel q).source) :
    ((φ ∘ (extChartAt STModel q).symm) ∘ H.rechart p q) =ᶠ[𝓝 z]
      (φ ∘ (extChartAt STModel p).symm) := by
  let e := extChartAt STModel p
  let e' := extChartAt STModel q
  have hc : ContinuousAt e.symm z :=
    (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds hp)
  filter_upwards [(isOpen_extChartAt_target p).eventually_mem hp,
    hc.eventually ((isOpen_extChartAt_source q).eventually_mem hq)] with u hu hu'
  have hF : H.rechart p q u = e' (e.symm u) := by
    calc
      H.rechart p q u = H.rechart p q (e (e.symm u)) :=
        congrArg (H.rechart p q) (e.right_inv hu).symm
      _ = _ := H.rechart_val (e.map_target hu) q
  change φ (e'.symm (H.rechart p q u)) = φ (e.symm u)
  rw [hF,e'.left_inv hu']

/-- The genuine translated scalar test and the written stationary map
are mutually consistent in a whole chart neighborhood. -/
theorem actualTestWrite_stationary_germ (φ : M → ℝ) (t : ℝ) {p q : M} {z : SpaceTimeModel}
    (hp : z ∈ (extChartAt STModel p).target)
    (hq : H.flow.eval t ((extChartAt STModel p).symm z) ∈ (extChartAt STModel q).source) :
    ((φ ∘ (extChartAt STModel q).symm) ∘ H.stationWrite t p q) =ᶠ[𝓝 z]
      ((φ ∘ H.flow.eval t) ∘ (extChartAt STModel p).symm) := by
  let e := extChartAt STModel p
  let e' := extChartAt STModel q
  let y := H.flow.eval t ∘ e.symm
  have hc : ContinuousAt y z :=
    (H.metric_stationary t).1.continuous.continuousAt.comp
      ((continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds hp))
  filter_upwards [hc.eventually ((isOpen_extChartAt_source q).eventually_mem hq)] with u hu
  change φ (e'.symm (e' (y u))) = φ (y u)
  rw [e'.left_inv hu]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.nullArea_actualTestWrite_smooth
#print axioms EMClassification.ClassificationInput.actualTestWrite_rechart_germ
#print axioms EMClassification.ClassificationInput.actualTestWrite_stationary_germ
