import TOD2_NORM_ACTUAL_PHASE_MATRIX_READ_R5
import TOD2_NORM_TRUE_PHASE_C_SQUARE_FACTOR_R2
import TOD2_NORM_TRUE_PHASE_REGULARITY_AND_RATES_ONE_CUTOFF

/-! The positive transverse Gram matrix and its exact C
square come from the original physical spatial slots; the
symmetry used by the linear algebra is proved from H.g. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Manifold Topology ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4650
set_option maxHeartbeats 4100000
local notation "E" => SpaceModel
local notation "V" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace V M] [ChartedSpace E S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_normalized_spatial_is_true_symmetric
    (H:ClassificationInput (M:=M) (S:=S)) (Q:E→L[ℝ]E) (x:E) (far:H.R<‖Q x‖) :
    (H.normActualNormalizedSpatialMetric Q x)ᵀ=H.normActualNormalizedSpatialMetric Q x := by
  apply Matrix.ext
  intro i j
  change H.normActualNormalizedSpatialMetric Q x j i=H.normActualNormalizedSpatialMetric Q x i j
  let y := H.selectedEnd.ι (Q x)
  let u (i:Ix3) : TVec y := (0:ℝ) • H.T y + mfderiv CutModel STModel H.selectedEnd.ι (Q x) (Q (endUnitAxis i))
  have read (i j:Ix3) : H.normActualNormalizedSpatialMetric Q x i j=H.g y (u i) (u j) :=
    H.norm_real_normalized_cut_spatial_pair_original_h Q x far i j
  obtain ⟨L,law⟩ := H.lorentz y
  calc
    _ = H.g y (u j) (u i) := read j i
    _ = _ := by
      rw [read i j,law (u j) (u i),law (u i) (u j)]
      have s : (∑k:Ix3,L (u j) k.succ * L (u i) k.succ) =
          ∑k:Ix3,L (u i) k.succ * L (u j) k.succ :=
        Finset.sum_congr rfl (fun k _=>mul_comm _ _)
      rw [s,mul_comm (L (u j) 0) (L (u i) 0)]

theorem ClassificationInput.norm_actual_null_far_same_C_square
    (H:ClassificationInput (M:=M) (S:=S)) (a τ:ℝ) (Q:E→L[ℝ]E) (x:E)
    (far:H.R<‖Q x‖) (f0:0<H.normActualNormalizedNullLapse a Q x) (t0:0≤τ) (t1:τ≤1/48)
    (B:1/2≤H.normActualNormalizedNullShift a Q x 2)
    (hh:∀i j:Ix3,|H.normActualNormalizedSpatialMetric Q x i j-(if i=j then 1 else 0)|≤τ)
    (hq:∀i:Fin 2,|normActualTransverseShiftRatio (H.normActualNormalizedNullShift a Q) x i|≤τ) :
    let p := normActualStationaryRawPhaseField (H.normActualNormalizedNullLapse a Q)
      (H.normActualNormalizedNullShift a Q) (H.normActualNormalizedSpatialMetric Q) x
    let C := normActualRawPhaseC p
    C*C=((C*C) 0 0) • (1:TransverseMatrix) := by
  intro p C
  have h := (norm_actual_stationary_C_same_scalar_square (H.normActualNormalizedNullLapse a Q x) τ
    (H.normActualNormalizedNullShift a Q x) (H.normActualNormalizedSpatialMetric Q x) f0 t0 t1
    (H.norm_actual_normalized_spatial_is_true_symmetric Q x far) B hh hq).2
  change C*C=(-(-((C*C) 0 0))) • (1:TransverseMatrix) at h
  simpa only [neg_neg] using h

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_normalized_spatial_is_true_symmetric
#print axioms EMClassification.ClassificationInput.norm_actual_null_far_same_C_square
