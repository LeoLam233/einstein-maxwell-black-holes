import TOD2_REALIZATION_KN_ACTUAL_SIGNED_BL_TRANSITION_R3
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Use q=-cos θ and the actual four coframe slots (dw-aS dφ,
dr,dq,A dφ-a dw). The physical determinant is -σ² everywhere on
the original signed chart, including the full root. -/
namespace EMClassification.KNConverse
open EMClassification.Tod3.ChartCovariance
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def knOriginalSignedQFrame (P : Parameters) (r S : ℝ) : Matrix Ix4 Ix4 ℝ :=
  !![1,0,0,-P.spin*S;0,1,0,0;0,0,1,0;-P.spin,0,0,radialA P r]

def knOriginalSignedQFrameMetric (P : Parameters) (ε r S : ℝ) : Matrix Ix4 Ix4 ℝ :=
  !![-radialDelta P r/sigma P r S,ε,0,0;ε,0,0,0;0,0,sigma P r S/S,0;0,0,0,S/sigma P r S]

def knOriginalSignedQMetric (P : Parameters) (ε : ℝ) : Cov2 := fun x =>
  let r := axisRead 1 x
  let S := 1-(axisRead 2 x)^2
  let L := knOriginalSignedQFrame P r S
  L.transpose * knOriginalSignedQFrameMetric P ε r S * L

theorem kn_actual_signed_q_frame_det
    (P:Parameters) (r S:ℝ) (hs:sigma P r S≠0) :
    (knOriginalSignedQFrame P r S).det=sigma P r S := by
  let a := P.spin
  let σ := sigma P r S
  let I : Matrix Ix4 Ix4 ℝ := 1
  let D : Matrix Ix4 Ix4 ℝ := Matrix.diagonal ![1,1,1,σ]
  let b := -a*S/σ
  let U := I.updateRow 0 (I 0 + b • I 3)
  let V := U*D
  have Udet : U.det=1 := by
    rw [show U.det=I.det from Matrix.det_updateRow_add_smul_self I (by decide : (0:Ix4)≠3) b]
    exact Matrix.det_one
  have Ddet : D.det=σ := by
    simp [D,Matrix.det_diagonal,Fin.prod_univ_four]
  have E : knOriginalSignedQFrame P r S=V.updateRow 3 (V 3 + (-a) • V 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [knOriginalSignedQFrame,V,U,D,I,Matrix.updateRow_apply,Matrix.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        Fin.sum_univ_four,Matrix.one_apply,Matrix.diagonal_apply,b,a]
    · field_simp [show σ≠0 from hs]
    · field_simp [show σ≠0 from hs]
      unfold σ sigma radialA
      ring
  rw [E,Matrix.det_updateRow_add_smul_self V (by decide : (3:Ix4)≠0) (-a)]
  change (U*D).det=σ
  rw [Matrix.det_mul,Udet,Ddet,one_mul]

theorem kn_actual_signed_q_frame_metric_det
    (P:Parameters) (ε r S:ℝ) (he:ε^2=1) (hS:S≠0) (hs:sigma P r S≠0) :
    (knOriginalSignedQFrameMetric P ε r S).det= -1 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [knOriginalSignedQFrameMetric,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove]
  field_simp [hS,hs]
  nlinarith only [he,congrArg (fun z:ℝ=>z*(S*(sigma P r S))) he]

theorem kn_actual_signed_q_metric_det
    (P:Parameters) (ε:ℝ) (x:SpaceTimeModel) (he:ε^2=1)
    (hS:0<1-(axisRead 2 x)^2) (hr:0<axisRead 1 x) :
    (knOriginalSignedQMetric P ε x).det=-(sigma P (axisRead 1 x) (1-(axisRead 2 x)^2))^2 := by
  let r := axisRead 1 x
  let S := 1-(axisRead 2 x)^2
  have hs : sigma P r S≠0 := by
    have E : sigma P r S=r^2+P.spin^2*(axisRead 2 x)^2 := by
      unfold sigma radialA S
      ring
    rw [E]
    exact (add_pos_of_pos_of_nonneg (pow_pos hr 2) (mul_nonneg (sq_nonneg _) (sq_nonneg _))).ne'
  rw [knOriginalSignedQMetric,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    kn_actual_signed_q_frame_det P r S hs,kn_actual_signed_q_frame_metric_det P ε r S he hS.ne' hs]
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_signed_q_frame_det
#print axioms EMClassification.KNConverse.kn_actual_signed_q_frame_metric_det
#print axioms EMClassification.KNConverse.kn_actual_signed_q_metric_det
