import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_NULL_FOLIATION_METRIC_PAYS_THE_ACTUAL_NONAFFINITY_OF_ITS_NATIVE_CLOCK_AS_A_SMOOTH_QUOTIENT_WITHOUT_ASSUMING_PREGEODESICITY_OR_A_GIVEN_AFFINE_LINE_R3
import GEODESIC_ACTUAL_METRIC_COORDINATE_ROWS_R2
import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4
import NULL_AREA_ACTUAL_VOLUME_NEGATIVE_R3
import TOD6_OTHER_END_ACTUAL_C30R_A_GENUINE_THREE_DIMENSIONAL_NULL_FOOT_IMMERSION_AND_ONE_PHYSICAL_VECTOR_WITH_NONZERO_CLOCK_PAIRING_ALREADY_SPAN_ALL_FOUR_SPACETIME_DIRECTIONS_R3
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

namespace ClassificationInput
theorem a_physical_null_immersion_of_codimension_one_needs_only_one_nonorthogonal_vector_to_read_both_its_smooth_nonaffinity_and_the_true_pregeodesic_equation_on_the_side_where_it_is_null
    (H:ClassificationInput (M:=M) (S:=S))(p:M){E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
    (j:E→SpaceTimeModel)(x w:E)(n:SpaceTimeModel)(rank:Module.finrank ℝ (E×ℝ)=Module.finrank ℝ SpaceTimeModel)
    (smooth:ContDiffAt ℝ ∞ j x)(fit:j x∈(extChartAt STModel p).target)(inj:Injective (fderiv ℝ j x)):
    let G:=coordTensor H.g p;let B:=fun v:E=>chartB G (j v);let K:=fun v:E=>fderiv ℝ j v w
    let A:=fun v:E=>immersionA G j v w;let a:=fun v:E=>(B v n (A v))/(B v n (K v))
    B x n (K x)≠0→ContDiffAt ℝ ∞ a x ∧ ContDiffAt ℝ ∞ A x ∧ ContDiffAt ℝ ∞ K x ∧
      ( (∀ᶠ v in 𝓝 x,∀u:E,immersionMetric G j v u w=0)→A x=a x • K x):=by
  intro G B K A a nz
  let e:=extChartAt STModel p
  let J:=mfderiv STModel STModel e.symm (j x)
  have bj:Bijective J:=actualWrittenInverseDerivative_bijective p (j x) fit
  have nr(v:SpaceTimeModel)(zero:∀u:SpaceTimeModel,B x u v=0):v=0:=by
    have h:J v=0:=by
      apply actualLorentz_nondegenerate H.g H.lorentz (e.symm (j x)) (J v)
      intro q
      obtain ⟨u,rfl⟩:=bj.2 q
      exact (chartB_physical H.g p (j x) u v).symm.trans (zero u)
    exact bj.1 (h.trans J.map_zero.symm)
  have sj1:ContDiffAt ℝ ∞ (fderiv ℝ j) x:=smooth.fderiv_right (by simp)
  have sk:ContDiffAt ℝ ∞ K x:=sj1.clm_apply contDiffAt_const
  have g0:ContDiffAt ℝ ∞ (chartB (coordTensor H.g p)) (j x):=(actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds fit)
  have gb:ContDiffAt ℝ ∞ B x:=by
    change ContDiffAt ℝ ∞ (chartB (coordTensor H.g p) ∘ j) x
    exact g0.comp x smooth
  have cg:ContDiffAt ℝ ∞ (fun v:E=>chartGamma G (j v)) x:=by
    have C:ContDiffAt ℝ ∞ (chartGamma G) (j x):=(actualChartGamma_smooth H.g H.g_smooth H.lorentz p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds fit)
    change ContDiffAt ℝ ∞ (chartGamma G ∘ j) x
    exact C.comp x smooth
  have d2:ContDiffAt ℝ ∞ (fun y:E=>fderiv ℝ (fderiv ℝ j) y w w) x:=((sj1.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have sa:ContDiffAt ℝ ∞ A x:=by
    apply (d2.add ((cg.clm_apply sk).clm_apply sk)).congr_of_eventuallyEq
    exact Eventually.of_forall (fun y=>(immersionSecond_diagonal G j y w).symm.trans (immersionSecond_apply G j y w w))
  have den:ContDiffAt ℝ ∞ (fun v:E=>B v n (K v)) x:=(gb.clm_apply contDiffAt_const).clm_apply sk
  have num:ContDiffAt ℝ ∞ (fun v:E=>B v n (A v)) x:=(gb.clm_apply contDiffAt_const).clm_apply sa
  refine ⟨num.div den nz,sa,sk,?_⟩
  intro rad
  let k:=K x
  let h:=B x k
  have cut(u:E):h (fderiv ℝ j x u)=0:=(chartB_symm H.g H.lorentz p (j x) k _).trans (rad.self_of_nhds u)
  have nn:h n≠0:=(chartB_symm H.g H.lorentz p (j x) k n).symm ▸ nz
  have full:∀v:SpaceTimeModel,∃u:E,∃a:ℝ,v=fderiv ℝ j x u+a • n:=(a_codimension_one_immersed_null_chart_agrees_with_the_kernel_of_its_physical_null_pairing_and_one_true_transverse_vector_completes_its_actual_columns (fderiv ℝ j x) h n inj rank cut nn).1
  have bn:k≠0:=by intro e0;apply nz;change B x n k=0;rw [e0,map_zero]
  exact (in_a_full_true_ordinary_null_sheet_chart_the_scalar_nonaffinity_of_its_own_clock_is_the_ratio_of_the_two_physical_transverse_pairings_and_is_not_an_independent_input G j x w n (smooth.of_le (by simp)) (actualMetricJetAt H.g H.g_smooth p (j x) fit) (actualWritten_lorentz_det_negative H.g H.lorentz p fit).ne (chartB_symm H.g H.lorentz p (j x)) nr full bn rad).2
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.a_physical_null_immersion_of_codimension_one_needs_only_one_nonorthogonal_vector_to_read_both_its_smooth_nonaffinity_and_the_true_pregeodesic_equation_on_the_side_where_it_is_null
