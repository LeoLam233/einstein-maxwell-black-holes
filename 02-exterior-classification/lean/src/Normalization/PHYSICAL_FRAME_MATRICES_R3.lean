import TOD2_NORM_MAXWELL_STRESS_R3
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing

/-! Exact contractions in a real signed orthonormal frame.
The frame change is pointwise; no derivative or change of spacetime
chart is imposed on the electromagnetic field. -/
namespace EMClassification
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 4100000

abbrev FrameMat := Matrix Ix4 Ix4 ℝ

def normDFrame : FrameMat := Matrix.diagonal normFrameSign

def normFramePullMat (P A : FrameMat) : FrameMat := P*A*P.transpose

theorem normDFrame_involution : normDFrame*normDFrame=1 := by
  unfold normDFrame
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst j
    simp [←pow_two,norm_frame_sign_sq]
  · simp [h]

theorem normDFrame_transpose : normDFrame.transpose=normDFrame := by
  unfold normDFrame
  ext i j; by_cases h : i=j <;> simp [Matrix.transpose_apply,h,eq_comm]

theorem norm_frame_change_inverse (P G : FrameMat)
    (gram : normFramePullMat P G=normDFrame) :
    G⁻¹=P.transpose*normDFrame*P := by
  have dunit : IsUnit normDFrame.det := by
    have d := congrArg Matrix.det normDFrame_involution
    rw [Matrix.det_mul,Matrix.det_one] at d
    apply isUnit_iff_ne_zero.mpr; intro h; rw [h,zero_mul] at d; exact zero_ne_one d
  have punit : IsUnit P.det := by
    by_contra h
    have z : P.det=0 := by by_contra hn; exact h (isUnit_iff_ne_zero.mpr hn)
    have d := congrArg Matrix.det gram
    simp only [normFramePullMat,Matrix.det_mul,z,zero_mul] at d
    exact dunit.ne_zero d.symm
  have pt : IsUnit P.transpose.det := by rw [Matrix.det_transpose];exact punit
  apply Matrix.inv_eq_left_inv
  calc
    _ = (((P.transpose*normDFrame*P)*G)*P.transpose)*P.transpose⁻¹ := by
      rw [mul_assoc (_*G),Matrix.mul_nonsing_inv _ pt,mul_one]
    _ = (P.transpose*(normDFrame*(P*G*P.transpose)))*P.transpose⁻¹ := by noncomm_ring
    _ = _ := by
      rw [show P*G*P.transpose=normDFrame from gram,normDFrame_involution,mul_one,
        Matrix.mul_nonsing_inv _ pt]

theorem norm_frame_change_quadratic (P G F : FrameMat) (gram : normFramePullMat P G=normDFrame) :
    normFramePullMat P (F*G⁻¹*F.transpose) =
      (normFramePullMat P F)*normDFrame*(normFramePullMat P F).transpose := by
  rw [norm_frame_change_inverse P G gram]
  unfold normFramePullMat
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
  noncomm_ring

theorem norm_frame_raw_inverse_transpose (P G : FrameMat) (gram : normFramePullMat P G=normDFrame) :
    (G⁻¹).transpose=G⁻¹ := by
  rw [norm_frame_change_inverse P G gram,Matrix.transpose_mul,Matrix.transpose_mul,
      Matrix.transpose_transpose,normDFrame_transpose]
  noncomm_ring

theorem norm_frame_change_scalar (P G F : FrameMat) (gram : normFramePullMat P G=normDFrame) :
    Matrix.trace ((F*G⁻¹*F.transpose)*(G⁻¹).transpose) =
      Matrix.trace (((normFramePullMat P F)*normDFrame*(normFramePullMat P F).transpose)*normDFrame) := by
  rw [norm_frame_raw_inverse_transpose P G gram]
  let Q := F*G⁻¹*F.transpose
  change Matrix.trace (Q*G⁻¹)=_
  calc
    _ = Matrix.trace ((Q*P.transpose*normDFrame)*P) := by rw [norm_frame_change_inverse P G gram]; congr 1;noncomm_ring
    _ = Matrix.trace (P*(Q*P.transpose*normDFrame)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (normFramePullMat P Q*normDFrame) := by unfold normFramePullMat;congr 1;noncomm_ring
    _ = _ := by unfold Q; rw [norm_frame_change_quadratic P G F gram]

theorem norm_frame_raw_stress_matrix (g f : Cov2) (x : SpaceTimeModel) :
    let G := g x
    let F := f x
    let A := F*G⁻¹*F.transpose
    let C := Matrix.trace (A*(G⁻¹).transpose)
    Matrix.of (emStress g f x) = A-(C/4) • G := by
  dsimp only
  have A (i j : Ix4) :
      (f x*(g x)⁻¹*(f x).transpose) i j =
        ∑ a,∑ b,f x i a*((g x)⁻¹) a b*f x j b := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
  have C :
      Matrix.trace (f x*(g x)⁻¹*(f x).transpose*((g x)⁻¹).transpose) =
        ∑ i,∑ a,f x i a*raiseTwo g f x i a := by
    change (∑ i,∑ j,(f x*(g x)⁻¹*(f x).transpose) i j*((g x)⁻¹) i j)=_
    unfold raiseTwo
    simp_rw [A,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  ext i j
  simp only [Matrix.of_apply,emStress,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,A,C]
  ring

theorem norm_actual_maxwell_stress_same_physical_frame
    (g f : Cov2) (x : SpaceTimeModel) (P : FrameMat)
    (gram : normFramePullMat P (g x)=normDFrame) :
    normFramePullMat P (Matrix.of (emStress g f x)) =
      Matrix.of (emStress normFlatFrame (fun _=>normFramePullMat P (f x)) x) := by
  rw [norm_frame_raw_stress_matrix, norm_frame_raw_stress_matrix]
  have F : normFlatFrame x=normDFrame := rfl
  have D : (normDFrame : FrameMat)⁻¹=normDFrame := Matrix.inv_eq_left_inv normDFrame_involution
  rw [F,D,normDFrame_transpose]
  have S := norm_frame_change_scalar P (g x) (f x) gram
  have T := norm_frame_change_quadratic P (g x) (f x) gram
  have L (A : FrameMat) (c : ℝ) :
      normFramePullMat P (A-c • g x)=normFramePullMat P A-c • normDFrame := by
    unfold normFramePullMat
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
    rw [show P*(g x)*P.transpose=normDFrame from gram]
  rw [L,S,T]

end
end EMClassification
#print axioms EMClassification.norm_frame_change_inverse
#print axioms EMClassification.norm_frame_change_scalar
#print axioms EMClassification.norm_actual_maxwell_stress_same_physical_frame

