import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_NULL_FOLIATION_METRIC_PAYS_THE_ACTUAL_NONAFFINITY_OF_ITS_NATIVE_CLOCK_AS_A_SMOOTH_QUOTIENT_WITHOUT_ASSUMING_PREGEODESICITY_OR_A_GIVEN_AFFINE_LINE_R3
import GEODESIC_ACTUAL_METRIC_COORDINATE_ROWS_R2
import NULL_AREA_ACTUAL_VOLUME_NEGATIVE_R3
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

theorem ClassificationInput.the_genuine_physical_metric_in_a_true_four_dimensional_null_room_supplies_its_native_clock_nonaffinity_by_the_room_own_transverse_column
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(F:E×ℝ→SpaceTimeModel)(x w:E)(wn:w≠0)
    (smooth:ContDiffAt ℝ (1+1) F (x,0)) (bij:Bijective (fderiv ℝ F (x,0)))
    (fit:F (x,0)∈(extChartAt STModel p).target)
    (rad:∀ᶠ y in 𝓝 x,∀u:E,immersionMetric (coordTensor H.g p) (fun z:E=>F (z,0)) y u w=0):
    let j:=fun z:E=>F (z,0);let d:=fderiv ℝ F (x,0);let k:=fderiv ℝ j x w
    let B:=chartB (coordTensor H.g p) (j x);let n:=d (0,1)
    let a:=immersionA (coordTensor H.g p) j x w
    B n k≠0 ∧ a=(B n a/B n k) • k:=by
  intro j d k B n a
  let e:=extChartAt STModel p
  let J:=mfderiv STModel STModel e.symm (j x)
  let L:E→L[ℝ] E×ℝ:=(ContinuousLinearMap.id ℝ E).prod 0
  have hf:HasFDerivAt F d (L x):=(smooth.differentiableAt (by decide)).hasFDerivAt
  have hj:HasFDerivAt j (d.comp L) x:=hf.comp x L.hasFDerivAt
  have dep:fderiv ℝ j x=d.comp L:=hj.fderiv
  have native(t:E):fderiv ℝ j x t=d (t,0):=by rw [dep];rfl
  have nr:∀v:SpaceTimeModel,(∀u:SpaceTimeModel,B u v=0)→v=0:=by
    intro v zero
    have jb:Bijective J:=actualWrittenInverseDerivative_bijective p (j x) fit
    have h:J v=0:=by
      apply actualLorentz_nondegenerate H.g H.lorentz (e.symm (j x)) (J v)
      intro q
      obtain ⟨u,rfl⟩:=jb.2 q
      exact (chartB_physical H.g p (j x) u v).symm.trans (zero u)
    exact jb.1 (h.trans J.map_zero.symm)
  have full:∀v:SpaceTimeModel,∃u:E,∃b:ℝ,v=fderiv ℝ j x u+b • n:=by
    intro v
    obtain ⟨⟨u,b⟩,rfl⟩:=bij.2 v
    refine ⟨u,b,?_⟩
    rw [native]
    change d (u,b)=d (u,0)+b • d (0,1)
    rw [←map_smul,←map_add];congr 1;ext <;> simp
  have nz:k≠0:=by
    intro zero
    have eq:d (w,0)=d 0:=(native w).symm.trans (zero.trans d.map_zero.symm)
    exact wn (congrArg Prod.fst (bij.1 eq))
  exact in_a_full_true_ordinary_null_sheet_chart_the_scalar_nonaffinity_of_its_own_clock_is_the_ratio_of_the_two_physical_transverse_pairings_and_is_not_an_independent_input
    (coordTensor H.g p) j x w n (smooth.comp x L.contDiff.contDiffAt)
    (actualMetricJetAt H.g H.g_smooth p (j x) fit) (actualWritten_lorentz_det_negative H.g H.lorentz p fit).ne
    (chartB_symm H.g H.lorentz p (j x)) nr full nz rad
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_genuine_physical_metric_in_a_true_four_dimensional_null_room_supplies_its_native_clock_nonaffinity_by_the_room_own_transverse_column
