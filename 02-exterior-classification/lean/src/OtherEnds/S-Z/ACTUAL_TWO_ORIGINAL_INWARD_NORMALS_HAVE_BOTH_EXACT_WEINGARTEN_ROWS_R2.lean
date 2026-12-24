import TOD6_OTHER_END_ACTUAL_COMPLETE_CORNER_STATE_WITH_SAME_SIGNED_FIELDS_AND_HESSIANS_R2
import TOD6_OTHER_END_ACTUAL_EVERY_FAR_BOUNDARY_SIGNED_CUT_ROOM_R4
import TOD6_OTHER_END_ACTUAL_WRITTEN_SCALE_ABS_AMBIENT_NORMAL
import TOD6_OTHER_END_ACTUAL_TRUE_CANONICAL_SIGNED_SHEET_HAS_EXACT_PHYSICAL_WEINGARTEN_ROW_R2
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

/-- Along a common tangent the two original inward normals have opposite
Weingarten sign. These are the canonical C¹ fields of the fixed signed
sheets; the native identifying factors κ,μ and both actual Hessians have
already been chosen together by the original marked room. -/
theorem OriginalKIDEndContext.other_end_actual_true_corner_has_both_exact_smooth_inward_Weingarten_rows
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s : ℝ,
      ∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s, R<‖B.c.x‖ → ∀ t : SpaceModel,
      fderiv ℝ B.f B.c.x t=0 → fderiv ℝ B.g B.c.x t=0 →
      let x := B.c.x
      let h := Q.endMetric
      let I := fun y => (h y)⁻¹
      let v := otherEndWrittenUnitConormal I B.f
      let w := otherEndWrittenUnitConormal I B.g
      let K := fun z => endMatrixPair (Q.endSecond x) t z
      ContDiffAt ℝ 1 v x ∧ ContDiffAt ℝ 1 w x ∧
        (∀ᶠ y in 𝓝 x, endMatrixPair (h y) (v y) (v y)=1 ∧ endMatrixPair (h y) (w y) (w y)=1) ∧
        (∀ z, endMatrixPair (h x) (fderiv ℝ v x t+normCutIntrinsicGamma h x t (v x)) z =
          K z - K (v x)*endMatrixPair (h x) (v x) z) ∧
        ∀ z, endMatrixPair (h x) (fderiv ℝ w x t+normCutIntrinsicGamma h x t (w x)) z =
          -K z + K (w x)*endMatrixPair (h x) (w x) z := by
  obtain ⟨r,hr,hBr⟩ := Q.other_end_actual_native_block_symm_inv_and_metric_read
  obtain ⟨b,_,hWg⟩ := Q.other_end_actual_canonical_signed_sheet_has_exact_native_Weingarten_pairings
  refine ⟨max r b,hr.trans (le_max_left _ _),?_⟩
  intro x₀ s B hX t htF htG
  let x := B.c.x
  let v := B.c.v
  let w := B.c.w
  let h := Q.endMetric x
  let I := fun y => (Q.endMetric y)⁻¹
  obtain ⟨_,hDet,_,hMat⟩ := hBr x ((le_max_left r b).trans_lt hX)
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
  rw [abs_of_pos B.κ_pos] at hLenF
  rw [abs_neg,abs_of_pos B.μ_pos] at hLenG
  have hFne : fderiv ℝ B.f x≠0 := by
    intro hz
    have he := hF (-v)
    rw [hz,zero_apply,hNV,mul_one] at he
    exact B.κ_pos.ne' he.symm
  have hGne : fderiv ℝ B.g x≠0 := by
    intro hz
    have he := hG w
    rw [hz,zero_apply,hNW,mul_one] at he
    exact B.μ_pos.ne' he.symm
  obtain ⟨hCf,hUf,df⟩ := hWg x ((le_max_right r b).trans_lt hX) B.f (-1) t
    (B.f_smooth.of_le (by simp)) hFne (fun z hz => by
      rw [B.f_Hessian t z htF hz,hLenF]
      ring)
  obtain ⟨hCg,hUg,dg⟩ := hWg x ((le_max_right r b).trans_lt hX) B.g 1 t
    (B.g_smooth.of_le (by simp)) hGne (fun z hz => by
      rw [B.g_Hessian t z htG hz,hLenG]
      ring)
  refine ⟨hCf,hCg,hUf.and hUg,?_,?_⟩
  · intro z
    convert df z using 1; ring
  · intro z
    convert dg z using 1; ring

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_true_corner_has_both_exact_smooth_inward_Weingarten_rows
