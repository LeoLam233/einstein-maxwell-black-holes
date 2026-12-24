import TOD6_OTHER_END_ACTUAL_CORNER_FUTURE_NATIVE_NULLS_R2
import TOD6_OTHER_END_ACTUAL_FAR_NATIVE_NULL_HAS_SAME_NORMAL_AND_SHIFT_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput

/-- Both genuinely raised same-corner conormals normalize to the same
original end normal plus a same-chart unit spatial velocity. The
physical vertical of the corner box is the original future one. -/
theorem other_end_actual_far_corner_both_true_normals_normalize_in_native_cut
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) :
    ∃ R ≥ E.R₀, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ D : H.OriginalOneSideCornerJetBox (E.ι x),
      let p := E.ι x
      let G := coordTensor H.g p
      let z := extChartAt STModel p p
      let qNeg := originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)
      let qPos := originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)
      let kNeg := chartBackward p p (-chartGradient G qNeg z)
      let kPos := chartBackward p p (-chartGradient G qPos z)
      let J := mfderiv CutModel STModel E.ι x
      FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))) →
      (∃ v : SpaceModel, ∃ a : ℝ, 0 < a ∧ kNeg = a • (E.normal x+J v) ∧ H.g p (J v) (J v) = 1) ∧
      (∃ v : SpaceModel, ∃ a : ℝ, 0 < a ∧ kPos = a • (E.normal x+J v) ∧ H.g p (J v) (J v) = 1) := by
  obtain ⟨R,hR,hRead⟩ := H.other_end_actual_far_native_normalized_null_has_original_spatial_direction E
  refine ⟨R,hR,?_⟩
  intro x hx D p G z qNeg qPos kNeg kPos J hW
  have hn := (E.normal_actual x (hR.trans_lt hx)).2.1
  obtain ⟨⟨_,hNeg,hNegT⟩,⟨_,hPos,hPosT⟩⟩ := D.actual_corner_raised_nulls_future_relative_to_original_cut _ hn hW
  have step (k : TVec p) (hk : H.g p k k = 0) (ht : H.g p (E.normal x) k < 0) :
      ∃ v : SpaceModel, ∃ a : ℝ, 0 < a ∧ k = a • (E.normal x+J v) ∧ H.g p (J v) (J v) = 1 := by
    let a : ℝ := -H.g p (E.normal x) k
    have ha : 0 < a := neg_pos.mpr ht
    let ℓ : TVec p := a⁻¹ • k
    have hℓ : H.g p ℓ ℓ = 0 := by
      change H.g p (a⁻¹ • k) (a⁻¹ • k) = 0
      simp only [map_smul,smul_apply,hk,smul_zero]
    have hℓn : H.g p (E.normal x) ℓ = -1 := by
      change H.g p (E.normal x) (a⁻¹ • k) = -1
      rw [map_smul]
      change a⁻¹ * H.g p (E.normal x) k = -1
      have h0 : H.g p (E.normal x) k = -a := by simp [a]
      rw [h0,mul_neg,inv_mul_cancel₀ ha.ne']
    obtain ⟨v,⟨hv,hh⟩,_⟩ := hRead x hx ℓ hℓ hℓn
    refine ⟨v,a,ha,?_,hh⟩
    calc
      k = a • ℓ := by change k = a • (a⁻¹ • k); rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
      _ = a • (E.normal x+J v) := by rw [hv]
  exact ⟨step kNeg hNeg hNegT,step kPos hPos hPosT⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_far_corner_both_true_normals_normalize_in_native_cut