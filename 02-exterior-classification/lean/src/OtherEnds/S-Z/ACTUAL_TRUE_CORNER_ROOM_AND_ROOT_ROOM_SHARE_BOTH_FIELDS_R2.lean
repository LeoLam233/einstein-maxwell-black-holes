import TOD6_OTHER_END_ACTUAL_COMPLETE_CORNER_STATE_WITH_SAME_SIGNED_FIELDS_AND_HESSIANS_R2
import TOD6_OTHER_END_ACTUAL_EVERY_FAR_BOUNDARY_SIGNED_CUT_ROOM_R4
import TOD6_OTHER_END_ACTUAL_WRITTEN_SCALE_ABS_AMBIENT_NORMAL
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

/-- Convert the genuine angle room to the exact root-room object without
reselecting its side, cut fields, normals or Hessians. The two inward
normals are -v and w for the original future null directions v,w. -/
theorem OriginalKIDEndContext.other_end_actual_same_corner_sheet_geometry_is_the_pressure_root_geometry
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s : ℝ,
      ∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s, R < ‖B.c.x‖ →
      ∃ D : OtherEndActualSignedCutRoom Q B.c.x B.c.l,
        D.W=B.W ∧ D.A=B.A ∧ D.f=B.f ∧ D.g=B.g ∧
        D.v= -B.c.v ∧ D.w=B.c.w := by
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
  have hLenF := other_end_actual_written_scale_is_absolute_same_ambient_normal
    h I B.f x (-v) B.κ B.κ hDet rfl hNV hF rfl
  have hLenG := other_end_actual_written_scale_is_absolute_same_ambient_normal
    h I B.g x w B.μ (-B.μ) hDet rfl hNW hG (by rw [abs_neg])
  have hHere : B.c.l.point ∈ B.W := B.c.marked.symm ▸ B.here
  let D : OtherEndActualSignedCutRoom Q x B.c.l :=
    ⟨B.W,B.A,B.f,B.g,-v,w,B.κ,B.μ,B.κ,-B.μ,B.W_open,hHere,B.A_open,B.inside,B.germ,
      fun p hp => B.persist p hp.2,original_actual_persistent_one_branch_detects_same_side_window
        Q.raw.outside B.W B.A B.persist,B.signs,B.f0,B.g0,B.f_smooth,B.g_smooth,
      B.κ_pos,B.μ_pos,hNV,hNW,hF,hG,hLenF,hLenG,B.f_Hessian,B.g_Hessian⟩
  exact ⟨D,rfl,rfl,rfl,rfl,rfl,rfl⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_same_corner_sheet_geometry_is_the_pressure_root_geometry
