import TOD6_OTHER_END_ACTUAL_PHYSICAL_LIP_PRODUCES_BOTH_NATIVE_EIGENROWS_R7
import TOD6_OTHER_END_ACTUAL_NATIVE_CONGRUENCE_READS_PHYSICAL_FORMS_R2
import TOD6_OTHER_END_ACTUAL_NATIVE_FRAME_SUM_EQUIV_R4

open Set Filter Function
open scoped Topology Manifold Matrix BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1300000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

private def asPhysicalBilinear (p : M)
    (B : TVec p →L[ℝ] TVec p →L[ℝ] ℝ) : TVec p →ₗ[ℝ] TVec p →ₗ[ℝ] ℝ where
  toFun u := (B u).toLinearMap
  map_add' u v := by ext w; exact congrArg (fun q : TVec p →L[ℝ] ℝ => q w) (map_add B u v)
  map_smul' a u := by ext w; exact congrArg (fun q : TVec p →L[ℝ] ℝ => q w) (map_smul B a u)

/-- The pointwise exact geometric receipts from one original selected
corner imply both physical L and star-L native contractions. All
scalar slots remain the original KID entries. -/
theorem OriginalKIDEndContext.other_end_actual_native_two_form_rows_from_same_physical_null_lip_split
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (x v w : SpaceModel)
    (s : ℝ) (hS : s=1 ∨ s= -1)
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (S₂ : (Fin 2 → ℝ) ≃ₗ[ℝ] Y) :
    let p := Q.selectedEnd.ι x
    let J := mfderiv CutModel STModel Q.selectedEnd.ι x
    let n := Q.selectedEnd.normal x
    let k := n+J v
    let l := n+J w
    let G := Q.actualOtherEndNativeFrameMetric x
    let F := Q.actualOtherEndNativeKillingSkewMatrix x
    let D := physicalPointDual G F s
    let K : ActualCovector M := fun y => Q.raw.g y (Q.raw.T y)
    ∀ (E : (Ix4 → ℝ) ≃ₗ[ℝ] TVec p)
      (_hE : ∀ u, E u = Q.otherEndActualNativeFrameSum x u)
      (P : Y →ₗ[ℝ] TVec p) (L : ((ℝ × ℝ) × Y) ≃ₗ[ℝ] TVec p)
      (_hL : ∀ (a b : ℝ) (y : Y), L ((a,b),y) = a • k+b • l+P y)
      (_hDet : G.det < 0)
      (_hk : Q.raw.g p k k = 0) (_hl : Q.raw.g p l l = 0) (_hkl : Q.raw.g p k l ≠ 0)
      (_hCross : ∀ y, Q.raw.g p k (P y) = 0 ∧ Q.raw.g p l (P y) = 0)
      (_hCrossA : ∀ y, actualExteriorOne K p (P y) k = 0 ∧ actualExteriorOne K p (P y) l = 0),
      let u : Ix4 → ℝ := Fin.cases (1:ℝ) (fun i : Ix3 => v i)
      let v : Ix4 → ℝ := Fin.cases (1:ℝ) (fun i : Ix3 => w i)
      ∃ a b : ℝ,
        (∀ j, ∑ i, u i*F i j = a*(∑ i, u i*G i j)) ∧
        (∀ j, ∑ i, v i*F i j = (-a)*(∑ i, v i*G i j)) ∧
        (∀ j, ∑ i, u i*D i j = b*(∑ i, u i*G i j)) ∧
        (∀ j, ∑ i, v i*D i j = (-b)*(∑ i, v i*G i j)) := by
  intro p J n k l G F D K E hE P L hL hDet hk hl hkl hCross hCrossA u v'
  let B := asPhysicalBilinear p (Q.raw.g p)
  let T := asPhysicalBilinear p ((1/2:ℝ) • actualExteriorOne K p)
  have hTRead (a b : TVec p) : T a b = actualExteriorOne K p a b / 2 := by
    change ((1/2:ℝ) • actualExteriorOne K p) a b = _
    simp only [smul_apply,smul_eq_mul]
    ring
  have hAlt (a b : TVec p) : T a b = -T b a := by
    rw [hTRead,hTRead]
    rw [actualExteriorOne_eval,actualExteriorOne_eval]
    simp only [exteriorOneAt,sub_apply,ContinuousLinearMap.flip_apply]
    ring
  have hCrossT (y : Y) : T k (P y) = 0 ∧ T l (P y) = 0 := by
    obtain ⟨hA,hB⟩ := hCrossA y
    constructor
    · rw [hAlt,hTRead,hA,zero_div,neg_zero]
    · rw [hAlt,hTRead,hB,zero_div,neg_zero]
  have hRead (J' : FourMatrix) (i j : Ix4) :
      (J'.transpose*G*J') i j = B (E fun a => J' a i) (E fun a => J' a j) ∧
      (J'.transpose*F*J') i j = T (E fun a => J' a i) (E fun a => J' a j) := by
    rw [hE,hE,hTRead]
    exact Q.other_end_actual_native_congruence_reads_both_physical_forms x J' i j
  have hu : E u = k := (hE u).trans (Q.other_end_actual_native_normalized_null_sum_exact x v)
  have hv : E v' = l := (hE v').trans (Q.other_end_actual_native_normalized_null_sum_exact x w)
  exact other_end_actual_physical_same_lip_split_produces_both_native_eigenrows E S₂ B T
    (fun a b => actualMetric_symmetry Q.raw.g Q.raw.lorentz p a b) hAlt k l u v' hu hv
    P L hL hk hl hkl hCross hCrossT G F s hS hDet hRead

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_two_form_rows_from_same_physical_null_lip_split