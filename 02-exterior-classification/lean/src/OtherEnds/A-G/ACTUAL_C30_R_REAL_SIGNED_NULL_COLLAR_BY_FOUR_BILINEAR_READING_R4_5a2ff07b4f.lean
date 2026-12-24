import TOD6_OTHER_END_ACTUAL_C30R_THE_SAME_FOUR_ORIGINAL_GAUSSIAN_NULL_COORDINATES_READ_THE_SIGNED_TRANSVERSE_EXPONENTIAL_RADIUS_AND_BOTH_HORIZON_LABELS_ON_A_RADIALLY_CONVEX_OPEN_ROOM_R2
import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
import TOD6_OTHER_END_ACTUAL_C30R_ONE_GENUINE_ZERO_SECTION_OF_THE_NATIVE_TRANSVERSE_EXPONENTIAL_OWNS_A_UNIFORM_SIGNED_RADIUS_WITH_ITS_ORIGINAL_AFFINE_GEODESIC_AND_BOTH_ACTUAL_RELATIVE_TWO_JETS_FOR_EVERY_LOCAL_LABEL_R4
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
open WedgeEdge
def actualSingleNullWrittenPullback (g:MetricField M)(c:M)(j:ℝ×(ℝ×(ℝ×ℝ))→SpaceTimeModel):Cov2:=
  fun z i k=>immersionMetric (coordTensor g c) (j ∘ actualSingleNullCollarRead) z (eAxis i) (eAxis k)

theorem the_same_original_metric_read_in_the_signed_radius_and_two_physical_labels_is_its_actual_smooth_pullback_with_the_correct_native_radial_column_in_every_slot
    (H:ClassificationInput (M:=M) (S:=S))(c:M)(j:ℝ×(ℝ×(ℝ×ℝ))→SpaceTimeModel)
    (D:Set (ℝ×(ℝ×(ℝ×ℝ))))(_Do:IsOpen D)
    (target:∀z∈D,j z∈(extChartAt STModel c).target)(sm:∀z∈D,ContDiffAt ℝ ∞ j z):
    let K:=actualSingleNullCollarRead;let V:=K ⁻¹' D;let g:=actualSingleNullWrittenPullback H.g c j
    (∀i k:Ix4,ContDiffOn ℝ ∞ (fun z=>g z i k) V) ∧
      (∀z∈V,∀i k:Ix4,g z i k=g z k i) ∧
      ∀z∈V,∀i k:Ix4,g z i k=immersionMetric (coordTensor H.g c) j (K z) (K (eAxis i)) (K (eAxis k)):=by
  intro K V g
  let W:=j ∘ K
  let G:=coordTensor H.g c
  have reg (z:SpaceTimeModel)(hz:z∈V):ContDiffAt ℝ ∞ W z:=(sm _ hz).comp z K.contDiff.contDiffAt
  refine ⟨?_,?_,?_⟩
  · intro i k z hz
    have cw:ContDiffAt ℝ ∞ (chartB G ∘ W) z:=((actualChartB_smooth H.g H.g_smooth c).contDiffAt
      ((isOpen_extChartAt_target c).mem_nhds (target _ hz))).comp z (reg z hz)
    have dw:ContDiffAt ℝ ∞ (fderiv ℝ W) z:=(reg z hz).fderiv_right (m:=∞) (by simp)
    exact (((cw.clm_apply (dw.clm_apply (contDiffAt_const (c:=eAxis i)))).clm_apply
      (dw.clm_apply (contDiffAt_const (c:=eAxis k))))).contDiffWithinAt
  · intro z hz i k
    exact chartB_symm H.g H.lorentz c (W z) _ _
  · intro z hz i k
    change chartB G (j (K z)) (fderiv ℝ W z (eAxis i)) (fderiv ℝ W z (eAxis k))=_
    have h:fderiv ℝ W z=(fderiv ℝ j (K z)).comp K:=((sm _ hz).differentiableAt (by simp)).hasFDerivAt.comp z K.hasFDerivAt |>.fderiv
    rw [h];rfl
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_same_original_metric_read_in_the_signed_radius_and_two_physical_labels_is_its_actual_smooth_pullback_with_the_correct_native_radial_column_in_every_slot
