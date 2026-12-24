import TOD2_NORM_TWIST_FRAME_BLOCK_R4
import TOD2_NORM_ACTUAL_NEAR_NULL_MAXWELL
import Mathlib.Tactic.FinCases

/-! The normal n of the actual stationary frame is exactly
(T-βY)/N. Its positively oriented true four-frame feeds
the Maxwell helicity cancellation, without a separately
chosen near-null frame. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Matrix BigOperators Real ComplexConjugate
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 3550000

def normStationaryTimeToUnitNormal (N β : ℝ) : FourMatrix :=
  !![N⁻¹,0,0,0; -β/N,1,0,0;0,0,1,0;0,0,0,1]

theorem norm_stationary_true_unit_normal_frame_matrix
    (N f β : ℝ) (N0 : 0<N) (exactN : N^2=f+β^2) :
    let A := normStationaryTimeToUnitNormal N β
    Aᵀ*normTwistGram f β*A=ηLorentzFour ∧ A.det=N⁻¹ := by
  intro A
  constructor
  · rw [show f=N^2-β^2 by linarith only [exactN]]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A,normStationaryTimeToUnitNormal,normTwistGram,ηLorentzFour,
        Tod3.Recovery.mpChartDiagonal,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ]
    all_goals try field_simp [N0.ne']
    all_goals ring
  · rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ]
    norm_num [A,normStationaryTimeToUnitNormal,Matrix.det_fin_three]

theorem norm_actual_stationary_frame_normal_feeds_maxwell_helicity
    (G F J : FourMatrix) (N f β : ℝ) (N0 : 0<N) (b0 : 0<β) (exactN : N^2=f+β^2)
    (s : ℝ) (hs : s=1∨s= -1) (G0 : G.det<0) (orientation : 0<s*J.det)
    (Jmet : normTwistGram f β=Jᵀ*G*J)
    (alt : ∀i j,F i j= -F j i) :
    let A := J*normStationaryTimeToUnitNormal N β
    let E := Aᵀ*F*A
    let D := Aᵀ*(physicalPointDual G F s)*A
    let W := complexPhysicalPair E D
    ((N:ℂ)*W 0 2+β*W 1 2)+Complex.I*((N:ℂ)*W 0 3+β*W 1 3)=
       ((f/(N+β):ℝ):ℂ)*(W 0 2+Complex.I*W 0 3) := by
  intro A E D W
  obtain ⟨met,det⟩ := norm_stationary_true_unit_normal_frame_matrix N f β N0 exactN
  have metA : ηLorentzFour=Aᵀ*G*A := by
    rw [←met,Jmet]
    simp [A,Matrix.transpose_mul,Matrix.mul_assoc]
  have detA : A.det=J.det*N⁻¹ := by unfold A;rw [Matrix.det_mul,det]
  have o : 0<s*A.det := by
    rw [detA,←mul_assoc]
    exact mul_pos orientation (inv_pos.mpr N0)
  exact norm_actual_EM_manuscript_transverse_cancellation G F A s N β f hs G0 o metA alt
    (by linarith only [exactN]) (add_pos N0 b0)

end
end EMClassification
#print axioms EMClassification.norm_stationary_true_unit_normal_frame_matrix
#print axioms EMClassification.norm_actual_stationary_frame_normal_feeds_maxwell_helicity
