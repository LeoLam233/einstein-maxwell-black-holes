import TOD6_OTHER_END_ACTUAL_COMPLETE_CORNER_STATE_WITH_SAME_SIGNED_FIELDS_AND_HESSIANS_R2
import TOD6_OTHER_END_ACTUAL_COALESCING_SIGNED_SHEETS_PRODUCE_THE_ORIGINAL_TRANSVERSE_TEST
import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_NO_FINITE_ESCAPE_R2
import TOD6_OTHER_END_ACTUAL_BOTH_CANONICAL_SHEET_UNIT_NORMALS_ARE_SAME_NATIVE_HORIZON_DIRECTIONS
import TOD6_OTHER_END_ACTUAL_ZERO_CURVE_FIRST_AND_SECOND_SAME_SHEET_JETS
import TOD6_OTHER_END_ACTUAL_TRUE_MARKED_CORNER_LOG_GAP_ALONG_SAME_PHYSICAL_ZERO_CURVE_R3
import TOD6_OTHER_END_ACTUAL_TRUE_SMALL_CORNER_UNIT_ARC_HAS_THE_EXACT_PHYSICAL_ACCELERATION_R4
import TOD6_OTHER_END_ACTUAL_EXACT_PHYSICAL_CORNER_LAWS_HAVE_A_JOINT_CARTESIAN_AF_PRICE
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


/-- Quantitative joint law in the genuine end. Its constants and remote
threshold are uniform over the original labels and the chosen arc. -/
theorem OriginalKIDEndContext.other_end_actual_physical_corner_coordinate_acceleration_and_log_gap_have_uniform_AF_price
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∃ C > 0, ∀ x₀ : Q.raw.outside, ∀ s : ℝ,
      ∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s, R < ‖B.c.x‖ →
      Q.raw.otherEndActualCutBilinear Q.selectedEnd B.c.x (B.c.v-B.c.w) (B.c.v-B.c.w) < 1 →
      ∀ (c : ℝ → SpaceModel) (t : ℝ), c t=B.c.x → ContDiffAt ℝ 2 c t →
      (∀ᶠ z in 𝓝 t, B.f (c z)=0 ∧ B.g (c z)=0) →
      (∀ᶠ z in 𝓝 t, Q.raw.otherEndActualCutBilinear Q.selectedEnd (c z) (deriv c z) (deriv c z)=1) →
      let I := fun y => (Q.endMetric y)⁻¹
      let v := otherEndWrittenUnitConormal I B.f
      let w := otherEndWrittenUnitConormal I B.g
      let weight := ‖B.c.x‖^(-1-Q.selectedEnd.exponent)
      ‖deriv (deriv c) t‖ ≤ C*weight ∧ ∃ D : ℝ,
        HasDerivAt (fun z => Real.log (Real.sqrt (endMatrixPair (Q.endMetric (c z))
          (v (c z)+w (c z)) (v (c z)+w (c z))))) D t ∧ |D| ≤ C*weight := by
  obtain ⟨r₁,hr,hAcc⟩ := Q.other_end_actual_true_small_corner_unit_arc_has_exact_acceleration_vector
  obtain ⟨r₂,_,hLog⟩ := Q.other_end_actual_physical_angle_log_gap_along_its_true_zero_curve
  obtain ⟨r₃,_,C,hC,hData⟩ := Q.other_end_actual_same_original_cut_joint_normal_price_inputs
  obtain ⟨b,_,hBr⟩ := Q.other_end_actual_native_block_symm_inv_and_metric_read
  let R := max (max r₁ r₂) (max r₃ b)
  refine ⟨R,hr.trans ((le_max_left r₁ r₂).trans (le_max_left _ _)),1300*C,by positivity,?_⟩
  intro x₀ s B hx hSmall c t he hc hZero hUnit
  let x := B.c.x
  let h := Q.raw.otherEndActualCutBilinear Q.selectedEnd x
  let W := ‖x‖^(-1-Q.selectedEnd.exponent)
  let v := B.c.v
  let w := B.c.w
  let u := deriv c t
  have hW : 0 ≤ W := Real.rpow_nonneg (norm_nonneg _) _
  have hA := hAcc x₀ s B (((le_max_left r₁ r₂).trans (le_max_left _ _)).trans_lt hx)
    hSmall c t he hc hZero hUnit
  have hL := hLog x₀ s B (((le_max_right r₁ r₂).trans (le_max_left _ _)).trans_lt hx) c t he hc hZero
  obtain ⟨_,hFloor,_,hSlots⟩ := hData x (((le_max_left r₃ b).trans (le_max_right _ _)).trans_lt hx)
  obtain ⟨_,_,_,hMat⟩ := hBr x (((le_max_right r₃ b).trans (le_max_right _ _)).trans_lt hx)
  have hRead (a b' : SpaceModel) := Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric Q.selectedEnd x a b'
  have hv : h v v=1 := (hRead v v).trans B.c.data.1
  have hw : h w w=1 := (hRead w w).trans B.c.data.2.1
  have hu : h u u=1 := by simpa only [he] using hUnit.self_of_nhds
  have hVel (z : SpaceModel) (hz : h z z=1) : ‖z‖ ≤ 2 := by
    have hp := hFloor z
    rw [hMat z z,hz] at hp
    by_contra! hg
    nlinarith only [hp,mul_pos (sub_pos.mpr hg) (show 0 < ‖z‖+2 by positivity)]
  have hSym (a b' : SpaceModel) : h a b' = h b' a :=
    (hRead a b').trans ((actualMetric_symmetry Q.raw.g Q.raw.lorentz _ _ _).trans (hRead b' a).symm)
  obtain ⟨_,hSum,_⟩ := other_end_actual_corner_gap_square_logarithmic_rate h hSym v w v hv hw
  have hq : 1 ≤ h (v+w) (v+w) := by linarith only [hSum,hSmall]
  obtain ⟨hPrice,hPrice'⟩ := other_end_actual_both_exact_corner_laws_have_uniform_cartesian_price
    Q.endMetric Q.endSecond x v w u (deriv (deriv c) t) (h (v+w) (v+w)) (C*W)
    (mul_nonneg hC.le hW) (fun i j => (hSlots i j).2.2.2.1) (fun i j => (hSlots i j).2.2.2.2.1)
    (fun i j => (hSlots i j).2.2.2.2.2) (hVel v hv) (hVel w hw) (hVel u hu) hq hA
  refine ⟨hPrice.trans_eq (by ring),_,hL,?_⟩
  exact hPrice'.trans (by nlinarith only [mul_nonneg hC.le hW])

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_physical_corner_coordinate_acceleration_and_log_gap_have_uniform_AF_price
