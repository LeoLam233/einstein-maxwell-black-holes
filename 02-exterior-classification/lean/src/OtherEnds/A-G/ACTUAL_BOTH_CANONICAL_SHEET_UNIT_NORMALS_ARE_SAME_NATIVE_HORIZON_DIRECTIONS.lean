import TOD6_OTHER_END_ACTUAL_COMPLETE_CORNER_STATE_WITH_SAME_SIGNED_FIELDS_AND_HESSIANS_R2
import TOD6_OTHER_END_ACTUAL_EVERY_FAR_BOUNDARY_SIGNED_CUT_ROOM_R4
import TOD6_OTHER_END_ACTUAL_NATIVE_WRITTEN_UNIT_CONORMAL_IDENTIFIES_ORIGINAL_ORIENTED_VECTOR
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- In the actual end chart both normalized gradients recover the original
two horizon directions with the physical coorientations -v,w. -/
theorem OriginalKIDEndContext.other_end_actual_both_canonical_sheet_units_are_the_original_inward_directions
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s : ℝ,
      ∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s, R < ‖B.c.x‖ →
      let I := fun y => (Q.endMetric y)⁻¹
      otherEndWrittenUnitConormal I B.f B.c.x = -B.c.v ∧
        otherEndWrittenUnitConormal I B.g B.c.x = B.c.w := by
  obtain ⟨R,hR,hBr⟩ := Q.other_end_actual_native_block_symm_inv_and_metric_read
  refine ⟨R,hR,?_⟩; intro x₀ s B hX
  let x := B.c.x
  let v := B.c.v
  let w := B.c.w
  let h := Q.endMetric x
  let I := fun y => (Q.endMetric y)⁻¹
  obtain ⟨_,hDet,_,hMat⟩ := hBr x hX
  have hBil (a b : SpaceModel) := Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric Q.selectedEnd x a b
  have hPhys (a b : SpaceModel) := (hMat a b).trans (hBil a b)
  have hF (u : SpaceModel) : fderiv ℝ B.f x u=B.κ*endMatrixPair h u (-v) := by
    rw [B.f_row,hBil,hPhys,actualMetric_symmetry Q.raw.g Q.raw.lorentz]
  have hG (u : SpaceModel) : fderiv ℝ B.g x u=B.μ*endMatrixPair h u w := by
    rw [B.g_row,hBil,hPhys,actualMetric_symmetry Q.raw.g Q.raw.lorentz]
  have hNV : endMatrixPair h (-v) (-v)=1 := by
    rw [hPhys]
    have hJ : mfderiv CutModel STModel Q.selectedEnd.ι x (-v) =
        -(mfderiv CutModel STModel Q.selectedEnd.ι x v) :=
      map_neg (mfderiv CutModel STModel Q.selectedEnd.ι x) v
    simp only [hJ,map_neg,neg_apply,neg_neg]
    exact B.c.data.1
  have hNW : endMatrixPair h w w=1 := (hPhys w w).trans B.c.data.2.1
  exact ⟨other_end_actual_native_written_unit_conormal_is_the_same_cooriented_physical_vector
    h I B.f x (-v) B.κ B.κ_pos hDet rfl hNV hF,
    other_end_actual_native_written_unit_conormal_is_the_same_cooriented_physical_vector
    h I B.g x w B.μ B.μ_pos hDet rfl hNW hG⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_both_canonical_sheet_units_are_the_original_inward_directions
