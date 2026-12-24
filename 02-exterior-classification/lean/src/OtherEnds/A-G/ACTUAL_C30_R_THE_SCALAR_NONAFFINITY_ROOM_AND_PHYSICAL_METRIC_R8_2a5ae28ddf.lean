import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_PHYSICAL_METRIC_IN_A_GENUINE_SMOOTH_TRANSVERSE_NULL_ROOM_DETERMINES_THE_SCALAR_ACCELERATION_OF_EACH_NATIVE_TIME_ORBIT_BY_ITS_OWN_FOURTH_COLUMN_R5
import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4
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

theorem ClassificationInput.the_scalar_returned_by_the_true_physical_transverse_column_of_a_native_horizon_chart_is_itself_jointly_smooth_in_its_clock_and_two_labels
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(F:E×ℝ→SpaceTimeModel)(x w:E)
    (smooth:ContDiffAt ℝ ∞ F (x,0))(fit:F (x,0)∈(extChartAt STModel p).target):
    let j:=fun y:E=>F (y,0);let k:=fun y:E=>fderiv ℝ j y w;let n:=fun y:E=>fderiv ℝ F (y,0) ((0:E),1)
    let G:=coordTensor H.g p;let B:=fun y:E=>chartB G (j y)
    let a:=fun y:E=>immersionA G j y w
    B x (n x) (k x)≠0 → ContDiffAt ℝ ∞ (fun y:E=>B y (n y) (a y)/B y (n y) (k y)) x:=by
  intro j k n G B a ne
  let L:E→L[ℝ]E×ℝ:=(ContinuousLinearMap.id ℝ E).prod 0
  have sj:ContDiffAt ℝ ∞ j x:=smooth.comp x L.contDiff.contDiffAt
  have sj1:ContDiffAt ℝ ∞ (fderiv ℝ j) x:=sj.fderiv_right (by simp)
  have sk:ContDiffAt ℝ ∞ k x:=sj1.clm_apply contDiffAt_const
  have sn:ContDiffAt ℝ ∞ n x:=((smooth.fderiv_right (m:=∞) (by simp)).comp x L.contDiff.contDiffAt).clm_apply contDiffAt_const
  have b0:ContDiffAt ℝ ∞ (chartB (coordTensor H.g p)) (j x):=(actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds fit)
  have mB:ContDiffAt ℝ ∞ B x:=by
    change ContDiffAt ℝ ∞ (chartB (coordTensor H.g p) ∘ j) x
    exact b0.comp x sj
  have mG:ContDiffAt ℝ ∞ (fun y:E=>chartGamma G (j y)) x:=by
    have go:ContDiffAt ℝ ∞ (chartGamma (coordTensor H.g p)) (j x):=(actualChartGamma_smooth H.g H.g_smooth H.lorentz p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds fit)
    change ContDiffAt ℝ ∞ (chartGamma (coordTensor H.g p) ∘ j) x
    exact go.comp x sj
  have d2:ContDiffAt ℝ ∞ (fun y:E=>fderiv ℝ (fderiv ℝ j) y w w) x:=
    ((sj1.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have sa:ContDiffAt ℝ ∞ a x:=by
    apply (d2.add ((mG.clm_apply sk).clm_apply sk)).congr_of_eventuallyEq
    exact Eventually.of_forall (fun y=>(immersionSecond_diagonal G j y w).symm.trans (immersionSecond_apply G j y w w))
  exact (((mB.clm_apply sn).clm_apply sa).div ((mB.clm_apply sn).clm_apply sk)) ne
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_scalar_returned_by_the_true_physical_transverse_column_of_a_native_horizon_chart_is_itself_jointly_smooth_in_its_clock_and_two_labels
