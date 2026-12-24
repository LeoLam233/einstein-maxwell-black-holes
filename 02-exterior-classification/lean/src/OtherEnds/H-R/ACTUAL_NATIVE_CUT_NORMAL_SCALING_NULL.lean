import GEODESIC_ACTUAL_CHART_CONE_R2
import TOD6_ACTUAL_HORIZON_WRITTEN_FUTURE_PAIR_R3
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

/-- Normalize a physical corner generator by the actual future cut
normal. This does not depend on the direction used to normalize the
earlier local ambient null graph. -/
theorem other_end_actual_future_null_scales_to_same_cut_normal
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (n k : TVec p)
    (hn : FutureTimelike H.g H.timeDirection p n)
    (hk : FutureCausal H.g H.timeDirection p k) (hZ : H.g p k k = 0) :
    ∃ s : ℝ, 0 < s ∧ H.g p n (s • k) = -1 ∧ H.g p (s • k) (s • k) = 0 := by
  let e := extChartAt STModel p
  let z := e p
  have hSrc : p ∈ e.source := mem_extChartAt_source p
  have hTgt : z ∈ e.target := e.map_source hSrc
  let C := actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous
    H.timelike_direction p (Subset.rfl : e.target ⊆ e.target)
  have hkC : ChartCausal (coordTensor H.g p) (writtenTime H.timeDirection p) z (chartForward p p k) := by
    apply (chartCausal_iff H.g H.timeDirection p z hTgt _).mpr
    change FutureCausal H.g H.timeDirection (e.symm (e p)) _
    rw [e.left_inv hSrc]
    change FutureCausal H.g H.timeDirection p (chartBackward p p (chartForward p p k))
    rwa [chartBackward_forward p p hSrc]
  have hnC : ChartTimelike (coordTensor H.g p) (writtenTime H.timeDirection p) z (chartForward p p n) := by
    apply (chartTimelike_iff H.g H.timeDirection p z hTgt _).mpr
    change FutureTimelike H.g H.timeDirection (e.symm (e p)) _
    rw [e.left_inv hSrc]
    change FutureTimelike H.g H.timeDirection p (chartBackward p p (chartForward p p n))
    rwa [chartBackward_forward p p hSrc]
  have hP := C.future_pair hTgt hkC hnC
  change chartB (coordTensor H.g p) (e p) (chartForward p p k) (chartForward p p n) < 0 at hP
  rw [chartB_read_right H.g p p hSrc,chartBackward_forward p p hSrc] at hP
  have hP' := (actualMetric_symmetry H.g H.lorentz p n k).trans_lt hP
  let s := (-H.g p n k)⁻¹
  refine ⟨s,inv_pos.mpr (neg_pos.mpr hP'),?_ ,?_⟩
  · rw [map_smul,smul_eq_mul]
    dsimp [s]
    field_simp [hP'.ne]
  · simp only [map_smul,smul_apply,smul_eq_mul,hZ,mul_zero]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_future_null_scales_to_same_cut_normal
