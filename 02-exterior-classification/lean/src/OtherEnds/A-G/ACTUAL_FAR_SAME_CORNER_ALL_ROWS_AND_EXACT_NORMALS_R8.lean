import TOD6_OTHER_END_ACTUAL_NATIVE_TWO_FORMS_FROM_ORIGINAL_NULL_LIP_SPLIT_R8
import TOD6_OTHER_END_ACTUAL_ORIGINAL_CORNER_UNIT_VELOCITIES_AND_T
import TOD6_OTHER_END_ACTUAL_ORIGINAL_CORNER_NATIVE_VELOCITIES_DISTINCT
import TOD6_OTHER_END_ACTUAL_NATIVE_NORMALIZED_NULLS_EXACT_PHYSICAL_SCREEN_R2
import TOD6_OTHER_END_ACTUAL_TWO_REAL_NATIVE_UNIT_VELOCITIES_NONZERO_NULL_PAIR_R5
import TOD6_OTHER_END_ACTUAL_ORIGINAL_LIP_TWO_COORDINATE_BASIS
import TOD6_OTHER_END_ACTUAL_NATIVE_GRAM_DET_EVENTUALLY_NEGATIVE
open Set Filter Function
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1400000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- Same original native physical end corner receipt. From the original
D with its true future column and the actual Killing form preserving the
two true normal kernels, get the two exact opposite eigenslots for each
of the original F and its original oriented dual. -/
theorem OriginalKIDEndContext.other_end_actual_far_same_corner_produces_all_rows_and_same_physical_normals
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (hS : s=1 ∨ s= -1) :
    ∃ R : ℝ, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ D : Q.raw.OriginalOneSideCornerJetBox (Q.selectedEnd.ι x),
      let p := Q.selectedEnd.ι x
      let Gp := coordTensor Q.raw.g p
      let z := extChartAt STModel p p
      let Y := OriginalCornerTransversePlane D.axis
      let U := fun y : Y => z+D.frame (D.timeActualLip y,D.spatialActualLip y)
      let qNeg := originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)
      let qPos := originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)
      let kNeg := chartBackward p p (-chartGradient Gp qNeg z)
      let kPos := chartBackward p p (-chartGradient Gp qPos z)
      let Fp : ActualCovector M := fun y => Q.raw.g y (Q.raw.T y)
      FutureTimelike Q.raw.g Q.raw.timeDirection p (chartBackward p p (D.frame (1,0))) →
      (∀ y : Y, actualExteriorOne Fp p (chartBackward p p (fderiv ℝ U 0 y)) kNeg = 0 ∧
        actualExteriorOne Fp p (chartBackward p p (fderiv ℝ U 0 y)) kPos = 0) →
      ∃ v w : SpaceModel, ∃ c d a b : ℝ,
        let k : Ix4 → ℝ := Fin.cases (1:ℝ) (fun i : Ix3 => v i)
        let l : Ix4 → ℝ := Fin.cases (1:ℝ) (fun i : Ix3 => w i)
        let G := Q.actualOtherEndNativeFrameMetric x
        let F := Q.actualOtherEndNativeKillingSkewMatrix x
        let Fstar := physicalPointDual G F s
        let J := mfderiv CutModel STModel Q.selectedEnd.ι x
        let n := Q.selectedEnd.normal x
        0 < c ∧ 0 < d ∧ kNeg = c • (n+J v) ∧ kPos = d • (n+J w) ∧ v ≠ w ∧
        Q.raw.g p (mfderiv CutModel STModel Q.selectedEnd.ι x v) (mfderiv CutModel STModel Q.selectedEnd.ι x v) = 1 ∧
        Q.raw.g p (mfderiv CutModel STModel Q.selectedEnd.ι x w) (mfderiv CutModel STModel Q.selectedEnd.ι x w) = 1 ∧
        (∀ j, ∑ i, k i*F i j = a*(∑ i, k i*G i j)) ∧
        (∀ j, ∑ i, l i*F i j = (-a)*(∑ i, l i*G i j)) ∧
        (∀ j, ∑ i, k i*Fstar i j = b*(∑ i, k i*G i j)) ∧
        (∀ j, ∑ i, l i*Fstar i j = (-b)*(∑ i, l i*G i j)) ∧
        (∑ i, Q.normOriginalKIDValueVec x i*k i) = 0 ∧
        (∑ i, Q.normOriginalKIDValueVec x i*l i) = 0 := by
  obtain ⟨R₁,_,hV⟩ := Q.other_end_actual_original_corner_two_native_unit_velocities_and_T
  obtain ⟨R₂,_,hE⟩ := Q.other_end_actual_native_frame_sum_is_linear_equiv
  obtain ⟨R₃,_,hPair⟩ := Q.raw.other_end_actual_two_distinct_true_native_velocities_give_nonzero_null_pair Q.selectedEnd
  obtain ⟨R₄,hDet⟩ := Q.other_end_actual_same_native_gram_determinant_eventually_negative
  let R := max (max R₁ R₂) (max R₃ R₄)
  refine ⟨R,?_⟩
  intro x hx D p Gp z Y U qNeg qPos kNeg kPos Fp hFuture hMixed
  have hx₁ : R₁ < ‖x‖ := ((le_max_left R₁ R₂).trans (le_max_left _ _)).trans_lt hx
  have hx₂ : R₂ < ‖x‖ := ((le_max_right R₁ R₂).trans (le_max_left _ _)).trans_lt hx
  have hx₃ : R₃ < ‖x‖ := ((le_max_left R₃ R₄).trans (le_max_right _ _)).trans_lt hx
  have hx₄ : R₄ < ‖x‖ := ((le_max_right R₃ R₄).trans (le_max_right _ _)).trans_lt hx
  let J := mfderiv CutModel STModel Q.selectedEnd.ι x
  let n := Q.selectedEnd.normal x
  obtain ⟨v,w,c,d,hc,hd,hK,hL,hv,hw,hTv,hTw⟩ := hV x hx₁ D hFuture
  let k := n+J v
  let l := n+J w
  have hSep := Q.raw.other_end_actual_same_corner_original_cut_velocities_ne Q.selectedEnd x v w c d D hK hL
  obtain ⟨hk,hl,hkl⟩ := hPair x v w hx₃ hSep hv hw
  obtain ⟨P,hPInj,hPRead,hPR⟩ :=
    D.other_end_actual_normalized_two_nulls_have_exact_original_physical_screen k l c d hc.ne' hd.ne' hK hL
  have hB (y : Y) := (hPR (P y)).mp ⟨y,rfl⟩
  have hA (y : Y) : actualExteriorOne Fp p (P y) k = 0 ∧ actualExteriorOne Fp p (P y) l = 0 := by
    obtain ⟨ha,hb⟩ := hMixed y
    have hKn : kNeg = c • k := hK
    have hLn : kPos = d • l := hL
    rw [←hPRead y,hKn,map_smul,smul_eq_mul] at ha
    rw [←hPRead y,hLn,map_smul,smul_eq_mul] at hb
    exact ⟨(mul_eq_zero.mp ha).resolve_left hc.ne',(mul_eq_zero.mp hb).resolve_left hd.ne'⟩
  let B : TVec p →ₗ[ℝ] TVec p →ₗ[ℝ] ℝ := {
    toFun := fun u => (Q.raw.g p u).toLinearMap
    map_add' := by intro u v; ext w; exact congrArg (fun q : TVec p →L[ℝ] ℝ => q w) (map_add (Q.raw.g p) u v)
    map_smul' := by intro a u; ext w; exact congrArg (fun q : TVec p →L[ℝ] ℝ => q w) (map_smul (Q.raw.g p) a u) }
  obtain ⟨L,hLR⟩ := other_end_actual_has_null_pair_and_same_screen_linear_equiv
    B (actualMetric_symmetry Q.raw.g Q.raw.lorentz p) k l hk hl hkl.ne P hPInj
    (fun y => (hB y).1) (fun y => (hB y).2) (fun w hwk hwl => (hPR w).mpr ⟨hwk,hwl⟩)
  obtain ⟨E,hER⟩ := hE x hx₂
  obtain ⟨a,b,h₁,h₂,h₃,h₄⟩ :=
    Q.other_end_actual_native_two_form_rows_from_same_physical_null_lip_split x v w s hS
      (originalCornerTransverseLabelCoefficients D.axis D.unit_axis)
      E hER P L hLR (hDet x hx₄) hk hl hkl.ne hB hA
  exact ⟨v,w,c,d,a,b,hc,hd,hK,hL,hSep,hv,hw,h₁,h₂,h₃,h₄,hTv,hTw⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_far_same_corner_produces_all_rows_and_same_physical_normals