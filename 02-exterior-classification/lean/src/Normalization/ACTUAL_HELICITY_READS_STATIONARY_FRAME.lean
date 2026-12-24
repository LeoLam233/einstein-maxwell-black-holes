import TOD2_NORM_ACTUAL_FRAME_NORMAL_AND_HELICITY_R2
import TOD2_NORM_REAL_STATIONARY_FRAME_MATRIX_R4
import TOD2_NORM_ACTUAL_DKILLING_ADAPTED_FRAME_ROWS_R3

/-! Read the helicity contraction in the same stationary
frame as the exact twist. Changing to the normal frame is
an exact matrix change: T=N n+βY, not an independent n. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
set_option maxRecDepth 4830
set_option maxHeartbeats 4500000

def normStationaryUnitNormalToTime (N β:ℝ) : FourMatrix :=
  !![N,0,0,0; β,1,0,0;0,0,1,0;0,0,0,1]

theorem norm_actual_stationary_unit_to_time_inverse (N β:ℝ) (p:0<N) :
    normStationaryTimeToUnitNormal N β*normStationaryUnitNormalToTime N β=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normStationaryTimeToUnitNormal,normStationaryUnitNormalToTime,Matrix.mul_apply,Matrix.one_apply,
      Fin.sum_univ_succ]
  all_goals field_simp [p.ne'] <;> ring

theorem norm_actual_time_from_same_normal_rows
    (F J:FourMatrix) (N β:ℝ) (N0:0<N) :
    let A := J*normStationaryTimeToUnitNormal N β
    let B := Aᵀ*F*A
    (Jᵀ*F*J) 0 2=N*B 0 2+β*B 1 2 ∧
      (Jᵀ*F*J) 0 3=N*B 0 3+β*B 1 3 := by
  intro A B
  let P := normStationaryUnitNormalToTime N β
  have h : A*P=J := by
    unfold A P
    rw [Matrix.mul_assoc,norm_actual_stationary_unit_to_time_inverse N β N0,Matrix.mul_one]
  have e : Jᵀ*F*J=Pᵀ*B*P := by
    unfold B
    conv_lhs => rw [←h]
    simp only [Matrix.transpose_mul,Matrix.mul_assoc]
  rw [e]
  constructor <;>
    simp [P,normStationaryUnitNormalToTime,Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_succ]

theorem norm_actual_same_stationary_frame_Maxwell_helicity_rows
    (G F J:FourMatrix) (N f β:ℝ) (N0:0<N) (β0:0<β) (eq:N^2=f+β^2)
    (s:ℝ) (hs:s=1∨s= -1) (gd:G.det<0) (ori:0<s*J.det)
    (hg:normTwistGram f β=Jᵀ*G*J) (alt:∀i j,F i j= -F j i) :
    let A := J*normStationaryTimeToUnitNormal N β
    let E := Aᵀ*F*A
    let B := Aᵀ*(physicalPointDual G F s)*A
    let U := complexPhysicalPair E B
    let K := complexPhysicalPair (Jᵀ*F*J) (Jᵀ*(physicalPointDual G F s)*J)
    K 0 2+Complex.I*K 0 3=((f/(N+β):ℝ):ℂ)*(U 0 2+Complex.I*U 0 3) := by
  intro A E B U K
  have x := norm_actual_stationary_frame_normal_feeds_maxwell_helicity G F J N f β N0 β0 eq s hs gd ori hg alt
  obtain ⟨p₂,p₃⟩ := norm_actual_time_from_same_normal_rows F J N β N0
  obtain ⟨q₂,q₃⟩ := norm_actual_time_from_same_normal_rows (physicalPointDual G F s) J N β N0
  have eq₂ : K 0 2=(N:ℂ)*U 0 2+β*U 1 2 := by
    unfold K U complexPhysicalPair
    rw [p₂,q₂]
    push_cast
    ring
  have eq₃ : K 0 3=(N:ℂ)*U 0 3+β*U 1 3 := by
    unfold K U complexPhysicalPair
    rw [p₃,q₃]
    push_cast
    ring
  rw [eq₂,eq₃]
  exact x

end
end EMClassification
#print axioms EMClassification.norm_actual_stationary_unit_to_time_inverse
#print axioms EMClassification.norm_actual_time_from_same_normal_rows
#print axioms EMClassification.norm_actual_same_stationary_frame_Maxwell_helicity_rows
