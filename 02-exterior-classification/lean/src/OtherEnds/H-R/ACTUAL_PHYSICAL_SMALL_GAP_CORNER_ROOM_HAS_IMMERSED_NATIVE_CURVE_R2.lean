import TOD6_OTHER_END_ACTUAL_COMPLETE_CORNER_STATE_WITH_SAME_SIGNED_FIELDS_AND_HESSIANS_R2
import TOD6_OTHER_END_ACTUAL_COALESCING_SIGNED_SHEETS_GIVE_NATIVE_ZERO_CURVE_R2
import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_NO_FINITE_ESCAPE_R2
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


/-- The original marked two signed fields have an actual smooth immersed
zero curve in the native end chart, with a two-sided inverse and nonzero
physical velocity. The same fields retain their signed Hessians in B. -/
def OtherEndOriginalCornerSheetRoom.HasNativeZeroCurve
    {Q : OriginalKIDEndContext (M:=M) (S:=S)} {x₀ : Q.raw.outside} {s : ℝ}
    (B : OtherEndOriginalCornerSheetRoom Q x₀ s) : Prop :=
    ∃ (ell : SpaceModel →L[ℝ] ℝ) (c : ℝ → SpaceModel),
      c (ell B.c.x)=B.c.x ∧ (∀ t, ell (c t)=t) ∧ ContDiffAt ℝ ∞ c (ell B.c.x) ∧
      ell (fderiv ℝ c (ell B.c.x) 1)=1 ∧ fderiv ℝ c (ell B.c.x) 1 ≠ 0 ∧
      (∀ᶠ y in 𝓝 B.c.x, (B.f y=0 ∧ B.g y=0) ↔ c (ell y)=y) ∧
      (∀ᶠ t in 𝓝 (ell B.c.x), B.f (c t)=0 ∧ B.g (c t)=0)

theorem OriginalKIDEndContext.other_end_actual_positive_gap_small_corner_room_has_native_immersed_curve
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s : ℝ,
      ∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s, R < ‖B.c.x‖ →
      Q.raw.otherEndActualCutBilinear Q.selectedEnd B.c.x (B.c.v-B.c.w) (B.c.v-B.c.w) < 1 →
      B.HasNativeZeroCurve := by
  obtain ⟨R,hR,hFloor⟩ := Q.raw.other_end_arbitrary_metricFloor Q.selectedEnd
  refine ⟨R,hR,?_⟩
  intro x₀ s B hX hSmall
  let x := B.c.x
  let v := B.c.v
  let w := B.c.w
  let h := Q.raw.otherEndActualCutBilinear Q.selectedEnd x
  have hRead (a b : SpaceModel) := Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric Q.selectedEnd x a b
  have hSym (a b : SpaceModel) : h a b = h b a := by
    change Q.raw.otherEndActualCutBilinear Q.selectedEnd x a b = _
    rw [hRead a b,actualMetric_symmetry Q.raw.g Q.raw.lorentz,←hRead b a]
  have hv : h v v = 1 := (hRead v v).trans B.c.data.1
  have hw : h w w = 1 := (hRead w w).trans B.c.data.2.1
  have hn : 0 < ‖v-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr B.c.data.2.2.1)
  have hLo : 0 < h (v-w) (v-w) := by
    rw [show h (v-w) (v-w) = _ from hRead (v-w) (v-w)]
    exact (mul_pos (by norm_num : (0:ℝ)<1/2) (sq_pos_of_pos hn)).trans_le (hFloor x hX (v-w))
  exact other_end_actual_same_signed_coalescing_sheets_have_a_native_immersed_zero_curve
    h hSym x v w B.κ B.μ B.κ_pos B.μ_pos hv hw hLo hSmall B.f B.g B.f0 B.g0 B.f_smooth B.g_smooth
    B.f_row B.g_row

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_positive_gap_small_corner_room_has_native_immersed_curve
