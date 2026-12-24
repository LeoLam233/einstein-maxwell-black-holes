import TOD2_NORM_INTRINSIC_SPLIT_R3
import TOD6_OTHER_END_ACTUAL_CUT_BILINEAR_SAME_POINT_READ
open Set Filter Function
open scoped Topology Matrix BigOperators
namespace EMClassification
noncomputable section

/-- The handwritten native Koszul expression pays its full three-slot
readback, not just an equality tested on Cartesian basis vectors. -/
theorem other_end_actual_native_christoffel_has_all_three_koszul_slots
    (h : SpatialCov2) (x : SpaceModel) (hinv : IsUnit (h x).det)
    (hh : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) x) (u v z : SpaceModel) :
    endMatrixPair (h x) z (normCutIntrinsicGamma h x u v) =
      (endMatrixPair (endMatrixDiff h x u) v z + endMatrixPair (endMatrixDiff h x v) u z
        - endMatrixPair (endMatrixDiff h x z) u v)/2 := by
  have hC (L : SpaceModel →L[ℝ] ℝ) (a : SpaceModel) :
      L a = ∑ i, a i * L (endUnitAxis i) := by
    conv_lhs => rw [←sum_smul_endUnitAxis a]
    simp only [map_sum,map_smul,smul_eq_mul]
  have hL (H : Matrix Ix3 Ix3 ℝ) (a b : SpaceModel) :
      endMatrixPair H a b = ∑ i, a i * endMatrixPair H (endUnitAxis i) b := by
    simp_rw [←other_end_actual_cut_bilinear_written_reads_matrix]
    exact hC ((otherEndCutBilinearWritten H).flip b) a
  have hR (H : Matrix Ix3 Ix3 ℝ) (a b : SpaceModel) :
      endMatrixPair H a b = ∑ i, b i * endMatrixPair H a (endUnitAxis i) := by
    simp_rw [←other_end_actual_cut_bilinear_written_reads_matrix]
    exact hC (otherEndCutBilinearWritten H a) b
  have hD : endMatrixPair (endMatrixDiff h x z) u v =
      ∑ i, z i * endMatrixPair (endMatrixDiff h x (endUnitAxis i)) u v := by
    simp_rw [←endMatrixPair_deriv hh]
    exact hC (fderiv ℝ (fun y => endMatrixPair (h y) u v) x) z
  let U (i : Ix3) := endMatrixPair (endMatrixDiff h x u) v (endUnitAxis i)
  let V (i : Ix3) := endMatrixPair (endMatrixDiff h x v) u (endUnitAxis i)
  let W (i : Ix3) := endMatrixPair (endMatrixDiff h x (endUnitAxis i)) u v
  calc
    _ = ∑ i, z i * normCutKoszulCov h x u v i := by
      rw [hL (h x) z (normCutIntrinsicGamma h x u v)]
      simp_rw [norm_cut_Koszul_cov_read h x u v _ hinv]
    _ = ∑ i, (z i * U i + z i * V i - z i * W i) * (2:ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro i _
      change z i*((U i+V i-W i)/2)=_
      ring
    _ = ((∑ i, z i * U i) + (∑ i, z i * V i) - ∑ i, z i * W i)/2 := by
      simp only [←Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,div_eq_mul_inv]
    _ = _ := by
      rw [hR (endMatrixDiff h x u) v z,hR (endMatrixDiff h x v) u z,hD]

/-- Metric compatibility for this same intrinsic Christoffel map. This
keeps the terms which cancel in the logarithmic angle-gap derivative. -/
theorem other_end_actual_same_native_metric_and_christoffel_are_exactly_compatible
    (h : SpatialCov2) (x : SpaceModel) (hinv : IsUnit (h x).det)
    (hh : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) x)
    (hs : ∀ᶠ y in 𝓝 x, ∀ v w, endMatrixPair (h y) v w=endMatrixPair (h y) w v)
    (u v w : SpaceModel) :
    endMatrixPair (endMatrixDiff h x u) v w =
      endMatrixPair (h x) (normCutIntrinsicGamma h x u v) w +
      endMatrixPair (h x) v (normCutIntrinsicGamma h x u w) := by
  have hF : (fun y => endMatrixPair (h y) v w) =ᶠ[𝓝 x] fun y => endMatrixPair (h y) w v :=
    hs.mono fun y hy => hy v w
  have hS : endMatrixPair (endMatrixDiff h x u) v w = endMatrixPair (endMatrixDiff h x u) w v := by
    rw [←endMatrixPair_deriv hh,←endMatrixPair_deriv hh]
    exact congrArg (fun L : SpaceModel →L[ℝ] ℝ => L u) hF.fderiv_eq
  rw [hs.self_of_nhds (normCutIntrinsicGamma h x u v) w,
    other_end_actual_native_christoffel_has_all_three_koszul_slots h x hinv hh u v w,
    other_end_actual_native_christoffel_has_all_three_koszul_slots h x hinv hh u w v,←hS]
  ring

end
end EMClassification
#print axioms EMClassification.other_end_actual_native_christoffel_has_all_three_koszul_slots
#print axioms EMClassification.other_end_actual_same_native_metric_and_christoffel_are_exactly_compatible
