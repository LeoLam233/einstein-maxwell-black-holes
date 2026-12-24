import TOD6_OTHER_END_ACTUAL_SAME_LIP_EXACT_DIFFERENTIAL_KERNEL
import TOD6_OTHER_END_ACTUAL_CORNER_REAL_CONTINUED_HEIGHTS_SIGNED_NULL_DUALS_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

/-- The two normalized *physical* nulls have exactly the same screen
as the immersion of the original lip. In particular the native
normal-plane basis can be adapted using the original lip tangent. -/
theorem other_end_actual_normalized_two_nulls_have_exact_original_physical_screen
    (D : H.OriginalOneSideCornerJetBox p) (k l : TVec p)
    (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    let V := OriginalCornerTransversePlane D.axis
    let z := extChartAt STModel p p
    let G := coordTensor H.g p
    let J := fun y : V => z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    let qNeg := originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)
    let qPos := originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)
    chartBackward p p (-chartGradient G qNeg z) = a • k →
    chartBackward p p (-chartGradient G qPos z) = b • l →
    ∃ P : V →ₗ[ℝ] TVec p, Injective P ∧
      (∀ y, P y = chartBackward p p (fderiv ℝ J (0:V) y)) ∧
      (∀ w : TVec p, w ∈ P.range ↔ H.g p k w = 0 ∧ H.g p l w = 0) := by
  intro V z G J qNeg qPos hk hl
  have hp : p ∈ (extChartAt STModel p).source := mem_extChartAt_source p
  obtain ⟨hInj,hKer⟩ := D.other_end_actual_same_lip_differential_exact_two_conormal_kernel
  obtain ⟨_,_,_,_,_,_,hNeg,hPos⟩ := D.actual_corner_continued_height_covectors_are_its_two_signed_null_duals
  let P : V →ₗ[ℝ] TVec p := ((chartBackward p p).comp (fderiv ℝ J 0)).toLinearMap
  have read (y : V) : P y = chartBackward p p (fderiv ℝ J 0 y) := rfl
  have hFwd (y : V) : chartForward p p (P y) = fderiv ℝ J 0 y := by
    rw [read,chartForward_backward p p hp]
  have readB (s : SpaceTimeModel) (w : TVec p) :
      chartB G z s (chartForward p p w) = H.g p (chartBackward p p s) w := by
    change chartB (coordTensor H.g p) (extChartAt STModel p p) s (chartForward p p w) = _
    rw [chartB_read_at_source H.g p p hp,chartBackward_forward p p hp]
  have hQ (w : TVec p) :
      qNeg (chartForward p p w) = -(a * H.g p k w) ∧
      qPos (chartForward p p w) = -(b * H.g p l w) := by
    constructor
    · rw [hNeg,readB]
      change -H.g p (chartBackward p p (-chartGradient G qNeg z)) w = _
      rw [hk,map_smul,smul_apply,smul_eq_mul]
    · have h := hPos (chartForward p p w)
      rw [neg_apply,readB] at h
      change -qPos (chartForward p p w) =
        H.g p (chartBackward p p (-chartGradient G qPos z)) w at h
      rw [hl,map_smul,smul_apply,smul_eq_mul] at h
      linarith only [h]
  refine ⟨P,?_,read,?_⟩
  · intro u v huv
    have hh := congrArg (chartForward p p) huv
    rw [hFwd,hFwd] at hh
    exact hInj hh
  intro w
  constructor
  · rintro ⟨u,rfl⟩
    have h := (hKer (fderiv ℝ J 0 u)).mp ⟨u,rfl⟩
    obtain ⟨hA,hB⟩ := hQ (P u)
    rw [hFwd,h.1] at hA
    rw [hFwd,h.2] at hB
    exact ⟨(mul_eq_zero.mp (neg_eq_zero.mp hA.symm)).resolve_left ha,
      (mul_eq_zero.mp (neg_eq_zero.mp hB.symm)).resolve_left hb⟩
  · rintro ⟨hr,hs⟩
    obtain ⟨hA,hB⟩ := hQ w
    rw [hr,mul_zero,neg_zero] at hA
    rw [hs,mul_zero,neg_zero] at hB
    obtain ⟨u,hu⟩ := (hKer _).mpr ⟨hA,hB⟩
    have huJ : fderiv ℝ J 0 u = chartForward p p w := hu
    exact ⟨u,by rw [read,huJ,chartBackward_forward p p hp]⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.other_end_actual_normalized_two_nulls_have_exact_original_physical_screen