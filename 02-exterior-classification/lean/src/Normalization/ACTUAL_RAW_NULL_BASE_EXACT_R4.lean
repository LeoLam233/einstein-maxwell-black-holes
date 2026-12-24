import TOD2_NORM_ACTUAL_RAW_PHASE_TUPLE_WORDS
import TOD2_NORM_REAL_STATIONARY_FRAME_MATRIX_R4
import TOD2_NORM_ACTUAL_HODGE_FIXED_PHASE_TAME_R4

/-! The actual limiting raw phase is nonsingular even though
its time axis is null. The normalized transverse C freezes
exactly to J, with no orientation change at large radius. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4670
set_option maxHeartbeats 3800000

def normStationaryRawNativeMetric (p:NormStationaryRawPhase) : NormNativePhaseEntries :=
  fun i j=>normOriginalStationaryMetricBlock p.1 p.2.1 (normStationaryRawPhaseMetric p) i j

private def normNullRawShift₀ : Fin 3→ℝ := fun i=>if i=2 then 1 else 0

private theorem norm_raw_null_base_h :
    normStationaryRawPhaseMetric normStationaryRawNullBase=1 := by
  ext i j
  simp [normStationaryRawPhaseMetric,normStationaryRawNullBase,Matrix.one_apply]

private theorem norm_raw_null_base_dual_sq :
    normActualFixedSpatialShiftSquare (1:Matrix (Fin 3) (Fin 3) ℝ) normNullRawShift₀=1 := by
  unfold normActualFixedSpatialShiftSquare normActualFixedSpatialShiftDual
  simp [normNullRawShift₀,dotProduct]

private theorem norm_raw_null_base_gram :
    normActualStationaryGramCoordinates (1:Matrix (Fin 3) (Fin 3) ℝ) normNullRawShift₀=(1,0,1) := by
  norm_num [normActualStationaryGramCoordinates,normTransverseActualSpatialGram,
    normTransverseActualHorizontal,normNullRawShift₀,Matrix.one_mulVec,dotProduct,Fin.sum_univ_succ]

theorem norm_original_raw_null_base_in_smooth_core :
    normStationaryRawSmoothCore normStationaryRawNullBase := by
  unfold normStationaryRawSmoothCore
  rw [norm_raw_null_base_h]
  change (1:Matrix (Fin 3) (Fin 3) ℝ).det≠0 ∧ normNullRawShift₀ 2≠0 ∧
    0<normActualFixedSpatialShiftSquare 1 normNullRawShift₀ ∧
    0<(0:ℝ)+(normActualFixedSpatialShiftLength 1 normNullRawShift₀)^2 ∧
    0<(normActualStationaryGramCoordinates 1 normNullRawShift₀).1 ∧
    0<(normActualStationaryGramCoordinates 1 normNullRawShift₀).2.2 ∧
    0<(normActualStationaryGramCoordinates 1 normNullRawShift₀).1*
      (normActualStationaryGramCoordinates 1 normNullRawShift₀).2.2-
        (normActualStationaryGramCoordinates 1 normNullRawShift₀).2.1^2
  have L : normActualFixedSpatialShiftLength (1:Matrix (Fin 3) (Fin 3) ℝ) normNullRawShift₀=1 := by
    change Real.sqrt (normActualFixedSpatialShiftSquare 1 normNullRawShift₀)=1
    rw [norm_raw_null_base_dual_sq,Real.sqrt_one]
  rw [norm_raw_null_base_dual_sq,L,norm_raw_null_base_gram]
  norm_num [normNullRawShift₀]

theorem norm_original_raw_null_base_C_is_quarter_turn :
    normActualStationaryCAt normStationaryRawNullBase.1 normStationaryRawNullBase.2.1
      (normStationaryRawPhaseMetric normStationaryRawNullBase)=normPhysicalPlanarQuarterTurn := by
  rw [norm_raw_null_base_h]
  change normActualStationaryCAt 0 normNullRawShift₀ 1=_
  have b : normActualFixedSpatialShiftLength (1:Matrix (Fin 3) (Fin 3) ℝ) normNullRawShift₀=1 := by
    change Real.sqrt (normActualFixedSpatialShiftSquare 1 normNullRawShift₀)=1
    rw [norm_raw_null_base_dual_sq,Real.sqrt_one]
  unfold normActualStationaryCAt normActualFixedSpatialLapse
  rw [norm_raw_null_base_gram,b]
  dsimp only
  have s4 : Real.sqrt (4:ℝ)=2 := by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_sq_eq_abs]
    norm_num
  have M : normGramPositiveInverseRootAt (1,0,1)=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [normGramPositiveInverseRootAt,normTransverseGramInverseRoot,normTransverseGramTraceRoot,
        normTransverseGramDiscriminant,Matrix.one_apply,s4]
  have V : normGramPositiveRootAt (1,0,1)=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [normGramPositiveRootAt,normTransverseGramRoot,normTransverseGramTraceRoot,
        normTransverseGramDiscriminant,Matrix.one_apply,s4]
  rw [M,V]
  simp [normActualPlanarTwistC]

theorem norm_original_raw_null_base_native_lorentz :
    (normNativePhaseMatrix (normStationaryRawNativeMetric normStationaryRawNullBase)).det= -1 := by
  change (normOriginalStationaryMetricBlock 0 normNullRawShift₀
    (normStationaryRawPhaseMetric normStationaryRawNullBase)).det= -1
  rw [norm_raw_null_base_h]
  let G := normOriginalStationaryMetricBlock 0 normNullRawShift₀ 1
  let J : FourMatrix := !![1,0,0,0;0,0,1,0;0,0,0,1;0,1,0,0]
  have j : J.det=1 := by
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    norm_num [J,Matrix.det_fin_three]
  have g : normTwistGram 0 1=Jᵀ*G*J := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [G,J,normTwistGram,normOriginalStationaryMetricBlock,normNullRawShift₀,Matrix.one_apply,
        Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ]
  have e := congrArg Matrix.det g
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,j,norm_twist_actual_frame_determinant] at e
  change G.det= -1
  linarith

end
end EMClassification
#print axioms EMClassification.norm_original_raw_null_base_in_smooth_core
#print axioms EMClassification.norm_original_raw_null_base_C_is_quarter_turn
#print axioms EMClassification.norm_original_raw_null_base_native_lorentz
