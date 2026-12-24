import GEODESIC_ACTUAL_AF_SPHERE_COEFFICIENT_R2
import TOD6_OTHER_END_ACTUAL_WRITTEN_SWEPT_PLANE_JET_R2
import DOC_ACTUAL_COVER_TAIL_SHEET
import DOC_ACTUAL_TAIL_COORDINATE_INVERSE_R4
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

theorem other_end_actual_positive_written_sweep_reads_spacelike_Killing
    (H : ClassificationInput (M:=M) (S:=S)) (p : H.outside)
    (P : SpaceModel →L[ℝ] ℝ) (c : P.ker → SpaceTimeModel) (q : P.ker)
    (hc : ContDiffAt ℝ ∞ c q) (h0 : c q = extChartAt STModel p.val p.val)
    (hPos : let Q := fun z : ℝ × P.ker => H.actualFlowboxWritten p (z.1,c z.2)
      ∀ w ≠ 0, 0 < H.g p.val (fderiv ℝ Q (0,q) w) (fderiv ℝ Q (0,q) w)) :
    0 < H.g p.val (H.T p.val) (H.T p.val) := by
  have hJ := (H.other_end_actual_written_swept_plane_jet p c q hc h0).2 (1,0)
  have hh := hPos (1,0) (by simp)
  rw [hJ,one_smul,map_zero,add_zero] at hh
  change 0 < H.g p.val (chartForward p.val p.val (H.T p.val))
    (chartForward p.val p.val (H.T p.val)) at hh
  simpa only [center_forward] using hh

/-- Numeric spacelikeness excludes the real distinguished closed tube
even without an identification of the marked end indices. -/
theorem other_end_actual_spacelike_Killing_outside_selected_tube
    (H : ClassificationInput (M:=M) (S:=S)) (p : H.outside) {r : ℝ}
    (hSp : 0 < H.g p.val (H.T p.val) (H.T p.val)) : p ∉ H.closedTube r := by
  rintro ⟨⟨t,u⟩,_,hEq⟩
  have ht := H.tail_timelike t u.property
  have hp : (H.tailRun (t,u)).val = H.tailSweep (t,u.val) := H.tailRun_val _
  have h : p.val = H.tailSweep (t,u.val) := (congrArg Subtype.val hEq).symm.trans hp
  rw [h] at hSp
  exact (not_lt_of_ge hSp.le) ht.1

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_positive_written_sweep_reads_spacelike_Killing
#print axioms EMClassification.ClassificationInput.other_end_actual_spacelike_Killing_outside_selected_tube
