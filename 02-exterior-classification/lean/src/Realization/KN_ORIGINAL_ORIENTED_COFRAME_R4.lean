import TOD4_ACTUAL_HODGE_EIGEN_WEDGE_R6
import TOD2_REALIZATION_KN_ORIGINAL_BL_OPTICAL_PRICE_R5

/-! C30R §9.1 off-axis positively oriented coframe. The true positive
q direction is q=-cos(theta), so the frame determinant is Sigma,
not minus Sigma as it is in the reversed x coordinate. -/
namespace EMClassification.KNConverse
open Tod4
open scoped BigOperators
noncomputable section
set_option autoImplicit false
local notation "M4" => (Matrix (Fin 4) (Fin 4) ℝ)

def knOrientedPhaseCoframe (A a s:ℝ) : M4 :=
  !![1,0,0,-a*s;0,1,0,0;0,0,1,0;-a,0,0,A]

def knOrientedPhysicalCoframe (A a s del sigm:ℝ) : M4 :=
  Matrix.diagonal ![Real.sqrt (del/sigm),Real.sqrt (sigm/del),
    Real.sqrt (sigm/s),Real.sqrt (s/sigm)]*knOrientedPhaseCoframe A a s

def knSamePhysicalMetric (A a s del sigm:ℝ) : M4 :=
  (knOrientedPhaseCoframe A a s).transpose*
    Matrix.diagonal ![-(del/sigm),sigm/del,sigm/s,s/sigm]*knOrientedPhaseCoframe A a s

theorem kn_actual_oriented_phase_coframe_determinant (A a s:ℝ) :
    (knOrientedPhaseCoframe A a s).det=A-a^2*s := by
  unfold knOrientedPhaseCoframe
  rw [Matrix.det_succ_row_zero]
  have h₁ : (3:Fin 4).succAbove (1:Fin 3)=1 := by decide
  have h₂ : (3:Fin 4).succAbove (2:Fin 3)=2 := by decide
  simp [Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix,h₁,h₂]
  ring

theorem kn_actual_oriented_coframe_is_positive_and_reads_metric
    (A a s del sigm:ℝ) (S:sigm=A-a^2*s) (d0:0<del) (s0:0<s) (g0:0<sigm) :
    0<(knOrientedPhysicalCoframe A a s del sigm).det ∧
    knSamePhysicalMetric A a s del sigm=
      (knOrientedPhysicalCoframe A a s del sigm).transpose*
        ηLorentzFour*knOrientedPhysicalCoframe A a s del sigm := by
  let v : Fin 4→ℝ := ![Real.sqrt (del/sigm),Real.sqrt (sigm/del),
    Real.sqrt (sigm/s),Real.sqrt (s/sigm)]
  let N := knOrientedPhaseCoframe A a s
  have d : (Matrix.diagonal v).det>0 := by
    rw [Matrix.det_diagonal]
    apply Finset.prod_pos
    intro i _
    fin_cases i <;> dsimp [v] <;> exact Real.sqrt_pos.2 (div_pos (by assumption) (by assumption))
  have Det : 0<(knOrientedPhysicalCoframe A a s del sigm).det := by
    change 0<(Matrix.diagonal v*N).det
    rw [Matrix.det_mul,kn_actual_oriented_phase_coframe_determinant]
    exact mul_pos d (S ▸ g0)
  have doub : (Matrix.diagonal v).transpose*ηLorentzFour*Matrix.diagonal v=
      Matrix.diagonal ![-(del/sigm),sigm/del,sigm/s,s/sigm] := by
    have ht : (Matrix.diagonal v).transpose=Matrix.diagonal v := by
      apply Matrix.ext
      intro i j
      by_cases h:i=j
      · subst j
        rfl
      · simp [h,Ne.symm h]
    unfold ηLorentzFour Tod3.Recovery.mpChartDiagonal
    rw [ht,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [v,←pow_two,Real.sq_sqrt,
      (div_pos d0 g0).le,(div_pos g0 d0).le,(div_pos g0 s0).le,(div_pos s0 g0).le]
  refine ⟨Det,?_⟩
  change N.transpose*Matrix.diagonal ![-(del/sigm),sigm/del,sigm/s,s/sigm]*N=
    (Matrix.diagonal v*N).transpose*ηLorentzFour*(Matrix.diagonal v*N)
  rw [←doub,Matrix.transpose_mul]
  simp only [mul_assoc]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_oriented_phase_coframe_determinant
#print axioms EMClassification.KNConverse.kn_actual_oriented_coframe_is_positive_and_reads_metric
