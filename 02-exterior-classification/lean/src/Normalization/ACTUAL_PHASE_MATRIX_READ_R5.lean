import TOD2_NORM_ACTUAL_FLOWBOX_CONTRACTION_TRANSPORT_R7
import TOD2_NORM_REAL_NATIVE_CUT_TENSOR_COVARIANCE_R3
import TOD2_NORM_ACTUAL_NORMALIZED_METRIC_SPATIAL_READ_R4
import TOD2_NORM_REAL_STATIONARY_FRAME_MATRIX_R4

/-! The normalized metric block is exactly the old physical
metric pulled by the single fixed Q and positive rescaling
of time. In this representation, distributions and Hodge
loops keep their actual pointwise fields. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold Topology ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4610
set_option maxHeartbeats 3600000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel

theorem norm_cartesianWrittenTail_actual_spatial_axis (i : Ix3) :
    normOriginalTailFrame.symm (eAxis i.succ)=((0:ℝ),endUnitAxis i) := by
  obtain ⟨time,space⟩ := nullArea_fluxBoxFrame_one_symm_coords (eAxis i.succ)
  apply Prod.ext
  · exact time.trans (by simp [eAxis,Ne.symm i.succ_ne_zero])
  · ext j
    change (normOriginalTailFrame.symm (eAxis i.succ)).2 j=(endUnitAxis i) j
    rw [show (normOriginalTailFrame.symm (eAxis i.succ)).2 j=eAxis i.succ j.succ from space j]
    simp [eAxis,endUnitAxis,eq_comm]

def normNullPhaseLinearProduct (a : ℝ) (Q : E→L[ℝ]E) : (ℝ×E)→L[ℝ](ℝ×E) :=
  (a⁻¹ • ContinuousLinearMap.fst ℝ ℝ E).prod (Q.comp (ContinuousLinearMap.snd ℝ ℝ E))

def normNullPhaseNativeSpacetimeLinear (a : ℝ) (Q : E→L[ℝ]E) : V4→L[ℝ]V4 :=
  normOriginalTailFrame.toContinuousLinearMap.comp
    ((normNullPhaseLinearProduct a Q).comp normOriginalTailFrame.symm.toContinuousLinearMap)

theorem norm_NullPhaseNative_ordinary_parts (a : ℝ) (Q : E→L[ℝ]E) (z : V4) :
    normOriginalTailFrame.symm (normNullPhaseNativeSpacetimeLinear a Q z)=
      (a⁻¹*(normOriginalTailFrame.symm z).1,Q (normOriginalTailFrame.symm z).2) := by
  unfold normNullPhaseNativeSpacetimeLinear
  change normOriginalTailFrame.symm
    (normOriginalTailFrame (normNullPhaseLinearProduct a Q (normOriginalTailFrame.symm z)))=_
  rw [normOriginalTailFrame.symm_apply_apply]
  rfl

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace E S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_null_phase_same_stationary_metric_matrix
    (H : ClassificationInput (M:=M) (S:=S)) (a : ℝ) (Q : E→L[ℝ]E) (z : V4)
    (far : H.R<‖Q (normOriginalTailFrame.symm z).2‖) :
    let x := (normOriginalTailFrame.symm z).2
    let L := normNullPhaseNativeSpacetimeLinear a Q
    let J := fluxTransferMatrix L
    let g := normOriginalStationaryMetricBlock (H.normActualNormalizedNullLapse a Q x)
      (H.normActualNormalizedNullShift a Q x) (H.normActualNormalizedSpatialMetric Q x)
    g=Jᵀ * (Matrix.of (H.normRealTailWrittenTensor H.g (L z))) * J := by
  intro x L J g
  have view (i j : Ix4) :
      (Jᵀ * (Matrix.of (H.normRealTailWrittenTensor H.g (L z))) * J) i j=
        H.normRealFlowCutTensor H.g (Q x)
          (normOriginalTailFrame.symm (L (eAxis i))) (normOriginalTailFrame.symm (L (eAxis j))) := by
    change ((fluxTransferMatrix L)ᵀ*(Matrix.of (H.normRealTailWrittenTensor H.g (L z)))*fluxTransferMatrix L) i j=_
    calc
      _=chartB (H.normRealTailWrittenTensor H.g) (L z) (L (eAxis i)) (L (eAxis j)) :=
        fluxTransferMatrix_pair (H.normRealTailWrittenTensor H.g) (L z) L i j
      _=_ := by
        rw [H.norm_real_native_tail_bilinear_is_original_cut]
        rw [norm_NullPhaseNative_ordinary_parts]
  have rT : normOriginalTailFrame.symm (L (eAxis 0))=(a⁻¹,0) := by
    rw [norm_NullPhaseNative_ordinary_parts,norm_cartesianWrittenTail_actual_time_axis]
    simp
  have rX (i:Ix3) : normOriginalTailFrame.symm (L (eAxis i.succ))=(0,Q (endUnitAxis i)) := by
    rw [norm_NullPhaseNative_ordinary_parts,norm_cartesianWrittenTail_actual_spatial_axis]
    simp
  have sym (u v:ℝ×E) : H.normRealFlowCutTensor H.g (Q x) u v=
      H.normRealFlowCutTensor H.g (Q x) v u :=
    actualMetric_symmetry H.g H.lorentz _ _ _
  ext i j
  rw [view]
  refine Fin.cases ?_ (fun i'=>?_) i <;> refine Fin.cases ?_ (fun j'=>?_) j
  · change -(H.normActualNormalizedNullLapse a Q x)=_
    rw [rT]
    exact H.norm_real_normalized_cut_time_pair_original_f a Q x
  · change H.normActualNormalizedNullShift a Q x _=_
    rw [rT,rX]
    exact H.norm_actual_null_shift_reads_real_flow_slice a Q x _
  · change H.normActualNormalizedNullShift a Q x _=_
    rw [rX,rT,sym]
    exact H.norm_actual_null_shift_reads_real_flow_slice a Q x _
  · change H.normActualNormalizedSpatialMetric Q x _ _=_
    simp only [rX]
    exact H.norm_real_normalized_cut_spatial_pair_original_h Q x far _ _

end
end EMClassification
#print axioms EMClassification.norm_cartesianWrittenTail_actual_spatial_axis
#print axioms EMClassification.ClassificationInput.norm_actual_null_phase_same_stationary_metric_matrix
