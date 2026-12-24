import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4
import TOD6_OTHER_END_ACTUAL_THE_TRUE_REFLECTED_AUXILIARY_SQUARE_OF_ANY_SMOOTH_FUTURE_NULL_PHYSICAL_FIELD_IS_POSITIVE_AND_SMOOTH_IN_EVERY_NATIVE_CHART_WHERE_THE_OBSERVER_IS_TIMELIKE_R3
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

theorem ClassificationInput.the_true_orientation_pairing_of_a_nonzero_intrinsic_null_generator_on_its_own_label_space_is_continuous_and_never_zero
    {B:Type*} [TopologicalSpace B] (H:ClassificationInput (M:=M) (S:=S)) (π:B→M)
    (pc:Continuous π) (Y:(b:B)→TVec (π b))
    (yc:∀a:B,ContinuousAt (fun b:B=>chartForward (π a) (π b) (Y b)) a)
    (n:∀a,H.g (π a) (Y a) (Y a)=0) (ne:∀a,Y a≠0):
    let q:=fun b:B=>H.g (π b) (Y b) (H.timeDirection (π b))
    Continuous q ∧ ∀a,q a≠0:=by
  let q:=fun b:B=>H.g (π b) (Y b) (H.timeDirection (π b))
  refine ⟨continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro a
    let j:=π a
    let e:=extChartAt STModel j
    let g:=chartB (coordTensor H.g j)
    let Z:=fun b:B=>chartForward j (π b) (Y b)
    let T:=writtenTime H.timeDirection j
    have room:π a∈e.source:=mem_extChartAt_source (π a)
    have target:e (π a)∈e.target:=e.map_source room
    have ecc:ContinuousAt e (π a):=(continuousOn_extChartAt j).continuousAt ((isOpen_extChartAt_source j).mem_nhds room)
    have ec:ContinuousAt (fun b:B=>e (π b)) a:=ecc.tendsto.comp (pc.continuousAt (x:=a)).tendsto
    have g0:ContinuousAt g (e (π a)):=((actualChartB_smooth H.g H.g_smooth j).contDiffAt ((isOpen_extChartAt_target j).mem_nhds target)).continuousAt
    have tc:ContinuousAt T (e (π a)):=(H.direction_continuous j).continuousAt ((isOpen_extChartAt_target j).mem_nhds target)
    have wc:ContinuousAt (fun b:B=>T (e (π b))) a:=tc.tendsto.comp ec.tendsto
    have gc:ContinuousAt (fun b:B=>g (e (π b))) a:=g0.tendsto.comp ec.tendsto
    have zc:ContinuousAt Z a:=yc a
    have qq:ContinuousAt (fun b:B=>g (e (π b)) (Z b) (T (e (π b)))) a:=(gc.clm_apply zc).clm_apply wc
    apply qq.congr_of_eventuallyEq
    have near:∀ᶠ b:B in 𝓝 a,π b∈e.source:=pc.continuousAt.eventually ((isOpen_extChartAt_source j).mem_nhds room)
    filter_upwards [near] with b hb
    have tr:T (e (π b))=chartForward j (π b) (H.timeDirection (π b)):=horizon_frame_written_generator_physical_read H.timeDirection j (π b) hb
    rw [tr]
    change H.g (π b) (Y b) (H.timeDirection (π b))=chartB (coordTensor H.g j) (e (π b)) (chartForward j (π b) (Y b)) (chartForward j (π b) (H.timeDirection (π b)))
    rw [chartB_read_at_source _ j (π b) hb,chartBackward_forward j (π b) hb,chartBackward_forward j (π b) hb]
  · intro a bad
    have e:=actualLorentz_causalPerp_nonnegative H.g H.lorentz (π a) (Y a) (H.timeDirection (π a)) (ne a) (n a).le bad
    exact (not_le_of_gt (H.timelike_direction _)) e
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_true_orientation_pairing_of_a_nonzero_intrinsic_null_generator_on_its_own_label_space_is_continuous_and_never_zero
