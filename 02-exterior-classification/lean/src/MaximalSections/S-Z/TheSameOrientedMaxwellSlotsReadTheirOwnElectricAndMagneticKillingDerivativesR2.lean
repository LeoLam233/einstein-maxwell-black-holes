
import integration_tod3.PairedFluxActualShiftedKillingNormalRows
import TOD4_HORIZONTAL_CONTACT_SLOT_R3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.SwitchedFlux Tod3.PairedGeometry Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

/-- Read the two actual contractions with Y in one physically oriented
normal frame. The shift contributes opposite cross-product terms in
the real and the dual rows; the sign is not selected independently
of the same horizontal Maxwell curvature. -/
theorem c30rTod5_the_same_oriented_Maxwell_contractions_read_the_two_true_contact_derivatives
    (g F : Cov2) (z n Y : SpaceTimeModel) (e : Ix3→SpaceTimeModel)
    (N : ℝ) (X : V3) (ε : ℝ) (eps : ε=1 ∨ ε= -1)
    (det : (g z).det<0) (alt : ∀ i j,F z i j= -F z j i)
    (split : Y=N • n+∑ i,X i • e i) :
    let T : Ix4→SpaceTimeModel := Fin.cases n e
    let J := (normFrameRows T).transpose
    let S := fun y=>physicalPointDual (g y) (F y) ε
    let E := actualPairElectricWritten F z J
    let B := actualPairMagneticWritten g F z J ε
    0<ε*J.det →
    (∀ i j,chartB g z (T i) (T j)=normDFrame i j) →
    (fun i=>chartB F z Y (e i))=horizontalElectricDerivative N X E B ∧
    (fun i=>chartB S z Y (e i))=horizontalMagneticDerivative N X E B := by
  intro T J S E B oj ortho
  have met : ηLorentzFour=J.transpose*g z*J := by
    rw [actualHorizontal_eta_same_frame_metric]
    simpa only [J,Matrix.transpose_transpose,normFramePullMat] using
      (norm_frame_gram_from_actual_ortho g z T ortho).symm
  have row₀ (i : Ix3) : chartB F z n (e i)= -E i := by
    have r := norm_frame_pull_reads_actual_cov F z T 0 i.succ
    change (J.transpose*F z*J) 0 i.succ=chartB F z n (e i) at r
    change chartB F z n (e i) = -(-(J.transpose*F z*J) 0 i.succ)
    rw [neg_neg,r]
  have row₁ (i : Ix3) : chartB S z n (e i)= -B i := by
    have r := norm_frame_pull_reads_actual_cov S z T 0 i.succ
    change (J.transpose*S z*J) 0 i.succ=chartB S z n (e i) at r
    change chartB S z n (e i) = -(-(J.transpose*S z*J) 0 i.succ)
    rw [neg_neg,r]
  have rows (i j : Ix3) :
      chartB F z (e i) (e j)= -horizontalCurvatureMatrix B i j ∧
      chartB S z (e i) (e j)=horizontalCurvatureMatrix E i j := by
    have data := actualNormalFrame_reads_spatial_Maxwell (g z) (F z) J ε eps det oj met alt i j
    change (J.transpose*F z*J) i.succ j.succ= -horizontalCurvatureMatrix B i j ∧
      (J.transpose*S z*J) i.succ j.succ=horizontalCurvatureMatrix E i j at data
    have rF := norm_frame_pull_reads_actual_cov F z T i.succ j.succ
    have rS := norm_frame_pull_reads_actual_cov S z T i.succ j.succ
    change (J.transpose*F z*J) i.succ j.succ=chartB F z (e i) (e j) at rF
    change (J.transpose*S z*J) i.succ j.succ=chartB S z (e i) (e j) at rS
    exact ⟨rF.symm.trans data.1,rS.symm.trans data.2⟩
  have p (H : Cov2) (i : Ix3) :
      chartB H z Y (e i)=N*chartB H z n (e i)+∑ j,X j*chartB H z (e j) (e i) := by
    rw [split]
    simp only [map_add,map_sum,map_smul,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  constructor
  · funext i
    rw [p F i,row₀ i]
    simp only [(fun j=>(rows j i).1)]
    fin_cases i <;>
      simp [horizontalElectricDerivative,horizontalCurvatureMatrix,cross3,
        Fin.sum_univ_three,smul_eq_mul] <;> ring
  · funext i
    rw [p S i,row₁ i]
    simp only [(fun j=>(rows j i).2)]
    fin_cases i <;>
      simp [horizontalMagneticDerivative,horizontalCurvatureMatrix,cross3,
        Fin.sum_univ_three,smul_eq_mul] <;> ring

#print axioms c30rTod5_the_same_oriented_Maxwell_contractions_read_the_two_true_contact_derivatives
end
end EMClassification.Tod4
