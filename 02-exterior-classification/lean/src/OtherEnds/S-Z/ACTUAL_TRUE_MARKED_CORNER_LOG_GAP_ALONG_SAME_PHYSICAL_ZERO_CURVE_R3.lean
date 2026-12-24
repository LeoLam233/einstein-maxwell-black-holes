import TOD6_OTHER_END_ACTUAL_COMPLETE_CORNER_STATE_WITH_SAME_SIGNED_FIELDS_AND_HESSIANS_R2
import TOD6_OTHER_END_ACTUAL_COALESCING_SIGNED_SHEETS_PRODUCE_THE_ORIGINAL_TRANSVERSE_TEST
import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_NO_FINITE_ESCAPE_R2
import TOD6_OTHER_END_ACTUAL_TWO_ORIGINAL_INWARD_NORMALS_HAVE_BOTH_EXACT_WEINGARTEN_ROWS_R2
import TOD6_OTHER_END_ACTUAL_NATIVE_OPPOSITE_INWARD_ROWS_PAY_THE_TRUE_LOG_GAP_RATE_R3
import TOD6_OTHER_END_ACTUAL_BOTH_CANONICAL_SHEET_UNIT_NORMALS_ARE_SAME_NATIVE_HORIZON_DIRECTIONS
import TOD6_OTHER_END_ACTUAL_ZERO_CURVE_FIRST_AND_SECOND_SAME_SHEET_JETS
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


/-- Exact logarithmic angle-gap law on the retained physical curve.
The formula uses the norm of the sum of the two canonical inward
normal fields of the fixed signed room. This is the actual gap w-v
at each genuine corner with this label, independently of swapping. -/
theorem OriginalKIDEndContext.other_end_actual_physical_angle_log_gap_along_its_true_zero_curve
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s : ℝ,
      ∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s, R < ‖B.c.x‖ →
      ∀ (c : ℝ → SpaceModel) (t : ℝ), c t=B.c.x → ContDiffAt ℝ 2 c t →
      (∀ᶠ z in 𝓝 t, B.f (c z)=0 ∧ B.g (c z)=0) →
      let h := Q.endMetric
      let I := fun y => (h y)⁻¹
      let v := otherEndWrittenUnitConormal I B.f
      let w := otherEndWrittenUnitConormal I B.g
      HasDerivAt (fun z => Real.log (Real.sqrt (endMatrixPair (h (c z))
        (v (c z)+w (c z)) (v (c z)+w (c z)))))
        (endMatrixPair (Q.endSecond B.c.x) (deriv c t) (B.c.v+B.c.w)/2) t := by
  obtain ⟨a,ha,hW⟩ := Q.other_end_actual_true_corner_has_both_exact_smooth_inward_Weingarten_rows
  obtain ⟨b,_,hV⟩ := Q.other_end_actual_both_canonical_sheet_units_are_the_original_inward_directions
  obtain ⟨r,_,C,_,hData⟩ := Q.other_end_actual_same_original_cut_joint_normal_price_inputs
  let R := max (max a b) r
  refine ⟨R,ha.trans ((le_max_left a b).trans (le_max_left _ _)),?_⟩
  intro x₀ s B hX c t hx hc hZero
  let I := fun y => (Q.endMetric y)⁻¹
  let N := otherEndWrittenUnitConormal I B.f
  let M' := otherEndWrittenUnitConormal I B.g
  let u := deriv c t
  let K := fun z => endMatrixPair (Q.endSecond B.c.x) u z
  have hf : ContDiffAt ℝ 2 B.f (c t) := hx.symm ▸ (B.f_smooth.of_le (by simp))
  have hg : ContDiffAt ℝ 2 B.g (c t) := hx.symm ▸ (B.g_smooth.of_le (by simp))
  have hF := (other_end_actual_zero_curve_has_both_native_signed_constraint_jets B.f c t hf hc
    (hZero.mono (fun _ h => h.1))).1
  have hG := (other_end_actual_zero_curve_has_both_native_signed_constraint_jets B.g c t hg hc
    (hZero.mono (fun _ h => h.2))).1
  rw [hx] at hF hG
  obtain ⟨hN,hM,hUnit,h₁,h₂⟩ := hW x₀ s B (((le_max_left a b).trans (le_max_left _ _)).trans_lt hX) u hF hG
  obtain ⟨hn,hm⟩ := hV x₀ s B (((le_max_right a b).trans (le_max_left _ _)).trans_lt hX)
  obtain ⟨hDet,hFloor,_,hSlots⟩ := hData B.c.x ((le_max_right _ _).trans_lt hX)
  have hNe : -B.c.v+B.c.w≠0 := by
    intro he
    have hEq : B.c.w-B.c.v=0 := by simpa only [sub_eq_add_neg,add_comm] using he
    exact B.c.data.2.2.1 (sub_eq_zero.mp hEq).symm
  have hPos : 0 < endMatrixPair (Q.endMetric B.c.x) (N B.c.x+M' B.c.x) (N B.c.x+M' B.c.x) := by
    change 0 < endMatrixPair _ (otherEndWrittenUnitConormal _ B.f _+otherEndWrittenUnitConormal _ B.g _)
      (otherEndWrittenUnitConormal _ B.f _+otherEndWrittenUnitConormal _ B.g _)
    rw [hn,hm]
    exact (show (0:ℝ)<(1/2)*‖-B.c.v+B.c.w‖^2 by positivity).trans_le (hFloor _)
  have hNear : ∀ᶠ y in 𝓝 B.c.x, r < ‖y‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds
    ((le_max_right (max a b) r).trans_lt hX)
  have hSym := hNear.mono fun y hy => (hData y hy).2.2.1
  have hDiff (i j : Ix3) := ((hSlots i j).1.differentiableAt (by simp))
  have hD := other_end_actual_two_inward_sheet_rows_pay_the_true_log_gap_rate
    Q.endMetric c N M' t u K (hc.differentiableAt (by decide)).hasDerivAt
    (hx.symm ▸ hDiff) (hx.symm ▸ hDet) (hx.symm ▸ hSym)
    (hx.symm ▸ hN.differentiableAt_one) (hx.symm ▸ hM.differentiableAt_one) (hx.symm ▸ hUnit)
    (hx.symm ▸ h₁) (hx.symm ▸ h₂) (hx.symm ▸ hPos)
  have hK : K (M' (c t))-K (N (c t)) = endMatrixPair (Q.endSecond B.c.x) u (B.c.v+B.c.w) := by
    change endMatrixPair _ _ (otherEndWrittenUnitConormal _ B.g (c t))-
      endMatrixPair _ _ (otherEndWrittenUnitConormal _ B.f (c t))=_
    rw [hx,hn,hm]
    simp_rw [←other_end_actual_cut_bilinear_written_reads_matrix]
    rw [map_add,map_neg]
    abel
  rw [hK] at hD
  exact hD

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_physical_angle_log_gap_along_its_true_zero_curve
