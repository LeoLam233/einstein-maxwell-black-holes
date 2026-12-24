import TOD2_NORM_KILLING_TRANSPORT_R2
import TOD2_NORM_KILLING_FROM_FLOW_R2
import GEODESIC_ACTUAL_STATIONARY_ISOMETRY
import DOC_ACTUAL_FLOWBOX_SMOOTH_FORWARD
import DOC_SWEEP_PHYSICAL_SLOTS_R2

/-! Apply the written-flow Killing identity to the actual original
stationary action and original spacetime metric on their common chart. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 3500000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

def normWrittenOriginalFlow (p : M) (a : ℝ×SpaceTimeModel) : SpaceTimeModel :=
  H.stationWrite a.1 p p a.2

theorem norm_original_written_flow_smooth (p : M) {z : SpaceTimeModel}
    (hz : z∈(extChartAt STModel p).target) :
    ContDiffAt ℝ ∞ (H.normWrittenOriginalFlow p) (0,z) := by
  let e := extChartAt STModel p
  let Ψ := fun a : ℝ×SpaceTimeModel=>H.flow.eval a.1 (e.symm a.2)
  let W := (univ : Set ℝ) ×ˢ e.target ∩ Ψ ⁻¹' e.source
  have hB : IsOpen ((univ : Set ℝ) ×ˢ e.target) := isOpen_univ.prod (isOpen_extChartAt_target p)
  have hΨ : ContinuousOn Ψ ((univ : Set ℝ) ×ˢ e.target) :=
    H.flow_smooth.continuous.continuousOn.comp
      (continuous_fst.continuousOn.prodMk
        ((continuousOn_extChartAt_symm p).comp continuous_snd.continuousOn (fun _ ha=>ha.2)))
      (fun _ _=>mem_univ _)
  have hW : IsOpen W := hΨ.isOpen_inter_preimage hB (isOpen_extChartAt_source p)
  have F : ContDiffOn ℝ ∞ (H.normWrittenOriginalFlow p) W :=
    stationary_written_joint_contDiffOn_top H.flow H.flow_smooth p p W (fun _ ha=>ha.1.2)
      (fun x hx=>by
        have hh : Ψ x ∈ e.source := hx.2
        simpa only [Ψ,e,extChartAt_source] using hh)
  have hzero : (0,z)∈W := by
    refine ⟨⟨mem_univ _,hz⟩,?_⟩
    change H.flow.eval 0 (e.symm z)∈e.source
    rw [H.flow.zero]
    exact e.map_target hz
  exact (F _ hzero).contDiffAt (hW.mem_nhds hzero)

theorem norm_original_generator_is_same_T (p : M) {z : SpaceTimeModel}
    (hz : z∈(extChartAt STModel p).target) :
    normWrittenFlowV (H.normWrittenOriginalFlow p) z=
      chartForward p ((extChartAt STModel p).symm z) (H.T ((extChartAt STModel p).symm z)) := by
  let e := extChartAt STModel p
  have hQ := (H.norm_original_written_flow_smooth p hz).differentiableAt (by simp)
  have he : H.flow.eval 0 (e.symm z)∈e.source := by rw [H.flow.zero]; exact e.map_target hz
  have hRead := actualChartGenerator_eq_timeDerivative H.flow H.T H.complete_generator
    p (e.symm z) 0 he
  dsimp only at hRead
  rw [H.flow.zero] at hRead
  exact (hRead.trans (jointChartTimeDifferential_eq_slice (H.normWrittenOriginalFlow p) 0 1 z hQ)).symm


theorem norm_original_stationary_identity_written (p : M) {z : SpaceTimeModel}
    (hz : z∈(extChartAt STModel p).target) :
    (fun y=>H.normWrittenOriginalFlow p (0,y))=ᶠ[𝓝 z] id := by
  let e := extChartAt STModel p
  filter_upwards [(isOpen_extChartAt_target p).eventually_mem hz] with y hy
  change e (H.flow.eval 0 (e.symm y))=y
  rw [H.flow.zero,e.right_inv hy]

theorem norm_original_written_metric_isometry (p : M) {z : SpaceTimeModel}
    (hz : z∈(extChartAt STModel p).target) :
    ∀ᶠ t in 𝓝 (0:ℝ),∀ A B,
      chartB (coordTensor H.g p) (H.normWrittenOriginalFlow p (t,z))
        (normWrittenFlowPush (H.normWrittenOriginalFlow p) t z A)
        (normWrittenFlowPush (H.normWrittenOriginalFlow p) t z B) =
      chartB (coordTensor H.g p) z A B := by
  let e := extChartAt STModel p
  let c : ℝ→M := fun t=>H.flow.eval t (e.symm z)
  let Q := H.normWrittenOriginalFlow p
  have V : c 0∈e.source := by change H.flow.eval 0 (e.symm z)∈e.source; rw [H.flow.zero];exact e.map_target hz
  have cC : ContinuousAt c 0 := (H.complete_generator (e.symm z)).1.continuous.continuousAt
  have JJ : ∀ᶠ a in 𝓝 ((0:ℝ),z),DifferentiableAt ℝ Q a := by
    have h₁ : ContDiffAt ℝ 1 Q (0,z) := (H.norm_original_written_flow_smooth p hz).of_le (by simp)
    exact (h₁.eventually (by simp)).mono (fun _ h=>h.differentiableAt (by decide))
  have C : ContinuousAt (fun t:ℝ=>(t,z)) 0 := continuousAt_id.prodMk continuousAt_const
  filter_upwards [cC.eventually ((isOpen_extChartAt_source p).eventually_mem V),C.eventually JJ] with t ht ht'
  intro A B
  have F (A : SpaceTimeModel) : normWrittenFlowPush Q t z A=fderiv ℝ (H.stationWrite t p p) z A :=
    (jointChartSpatialDifferential_eq_slice Q t z A ht').symm
  rw [F,F]
  exact H.stationWrite_metric t p p hz ht A B

theorem norm_original_true_written_killing (p : M) {z : SpaceTimeModel}
    (hz : z∈(extChartAt STModel p).target) :
    ContDiffAt ℝ 2 (normWrittenFlowV (H.normWrittenOriginalFlow p)) z ∧
      normKillingNear (coordTensor H.g p) (normWrittenFlowV (H.normWrittenOriginalFlow p)) z := by
  let Q := H.normWrittenOriginalFlow p
  have reg := H.norm_original_written_flow_smooth p hz
  have hp : ContDiffAt ℝ 2 (fun y:SpaceTimeModel=>((0:ℝ),y)) z := contDiffAt_const.prodMk contDiffAt_id
  have hV : ContDiffAt ℝ 2 (normWrittenFlowV Q) z :=
    (((reg.fderiv_right (m:=2) (by simp)).clm_apply contDiffAt_const).comp z hp)
  refine ⟨hV,?_⟩
  filter_upwards [(isOpen_extChartAt_target p).eventually_mem hz] with y hy
  intro A B
  exact norm_actual_stationary_writes_killing _ Q y
    (actualMetricConnectionAt H.g H.g_smooth H.lorentz p y hy)
    ((H.norm_original_written_flow_smooth p hy).of_le (by simp))
    (H.norm_original_stationary_identity_written p hy)
    (H.norm_original_written_metric_isometry p hy) A B

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_original_written_flow_smooth
#print axioms EMClassification.ClassificationInput.norm_original_true_written_killing

#print axioms EMClassification.ClassificationInput.norm_original_generator_is_same_T
