import EINSTEIN_MAXWELL
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Maxwell energy and every Ricci entry in the actual orthonormal
initial frame, using the project's exact stress normalization. -/
namespace EMClassification
open Matrix
open scoped BigOperators
noncomputable section
set_option maxRecDepth 3700
set_option maxHeartbeats 2600000

def normFrameSign (i : Ix4) : ℝ := if i=0 then -1 else 1

def normFlatFrame : Cov2 := fun _=>Matrix.diagonal normFrameSign

def normFrameSquare (F : Cov2) (x : SpaceTimeModel) : ℝ := ∑i,∑j,(F x i j)^2

theorem norm_frame_sign_sq (i : Ix4) : normFrameSign i^2=1 := by
  unfold normFrameSign
  split <;> norm_num

theorem norm_flat_frame_inverse (x : SpaceTimeModel) : (normFlatFrame x)⁻¹=normFlatFrame x := by
  apply Matrix.inv_eq_left_inv
  unfold normFlatFrame
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst j
    simp [←pow_two,norm_frame_sign_sq]
  · simp [h]

theorem norm_flat_raises_actual_two (F : Cov2) (x : SpaceTimeModel) (i j : Ix4) :
    raiseTwo normFlatFrame F x i j=normFrameSign i*normFrameSign j*F x i j := by
  unfold raiseTwo
  rw [norm_flat_frame_inverse]
  simp [normFlatFrame,Matrix.diagonal_apply,ite_mul,mul_ite]

theorem norm_flat_stress_actual_formula (F : Cov2) (x : SpaceTimeModel) (i j : Ix4) :
    emStress normFlatFrame F x i j =
      (∑a,normFrameSign a * (F x i a*F x j a))-
      normFlatFrame x i j/4*(∑a,∑b,(normFrameSign a*normFrameSign b)*(F x a b)^2) := by
  unfold emStress
  rw [norm_flat_frame_inverse]
  simp only [norm_flat_raises_actual_two]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    simp only [normFlatFrame,Matrix.diagonal_apply,mul_ite,ite_mul,zero_mul,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
    ring
  · congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

theorem norm_flat_stress_energy (F : Cov2) (x : SpaceTimeModel)
    (alt : ∀i j,F x i j= -F x j i) :
    emStress normFlatFrame F x 0 0=normFrameSquare F x/4 := by
  rw [norm_flat_stress_actual_formula]
  have h00 : F x 0 0=0 := by linarith only [alt 0 0]
  have H (i : Fin 3) : (F x i.succ 0)^2=(F x 0 i.succ)^2 := by rw [alt i.succ 0,neg_sq]
  unfold normFrameSquare
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (n:=3)]
  simp only [normFlatFrame,Matrix.diagonal_apply,normFrameSign,
    Fin.succ_ne_zero,ite_true,ite_false,neg_mul,mul_neg,one_mul,mul_one,h00,zero_pow (by decide : 2≠0),
    zero_mul,zero_add]
  have Q (i : Fin 3) : (F x i.succ 0)^2=(F x 0 i.succ)^2 := H i
  simp only [Q,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  ring

theorem norm_flat_stress_trace_zero (F : Cov2) (x : SpaceTimeModel) :
    ∑i,normFrameSign i*emStress normFlatFrame F x i i=0 := by
  let q := ∑a,∑b,(normFrameSign a*normFrameSign b)*(F x a b)^2
  have H (i : Ix4) :
      normFrameSign i*(∑a,normFrameSign a*(F x i a*F x i a))=
      ∑a,(normFrameSign i*normFrameSign a)*(F x i a)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have R (i : Ix4) : normFrameSign i*(normFrameSign i/4*q)=q/4 := by
    calc
      _ = (normFrameSign i)^2*q/4 := by ring
      _ = _ := by rw [norm_frame_sign_sq,one_mul]
  have rw₀ (i : Ix4) : normFrameSign i*emStress normFlatFrame F x i i=
      (∑a,(normFrameSign i*normFrameSign a)*(F x i a)^2)-q/4 := by
    have dg : normFlatFrame x i i=normFrameSign i := by simp [normFlatFrame]
    rw [norm_flat_stress_actual_formula,dg]
    change normFrameSign i*((∑a,normFrameSign a*(F x i a*F x i a))-normFrameSign i/4*q)=_
    rw [mul_sub,H,R]
  simp only [rw₀,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change q-4*(q/4)=0
  ring

theorem norm_frame_maxwell_component_price (F : Cov2) (x : SpaceTimeModel)
    (alt : ∀i j,F x i j= -F x j i) {Q : ℝ}
    (h : emStress normFlatFrame F x 0 0≤Q) (i j : Ix4) :
    (F x i j)^2≤4*Q := by
  rw [norm_flat_stress_energy F x alt] at h
  have hrow : (F x i j)^2≤∑b,(F x i b)^2 := by
    exact Finset.single_le_sum (fun b _=>sq_nonneg (F x i b)) (Finset.mem_univ j)
  have htotal : (∑b,(F x i b)^2)≤normFrameSquare F x :=
    Finset.single_le_sum (fun a _=>Finset.sum_nonneg (fun b _=>sq_nonneg (F x a b))) (Finset.mem_univ i)
  linarith only [hrow,htotal,h]

end
end EMClassification
#print axioms EMClassification.norm_flat_raises_actual_two
#print axioms EMClassification.norm_flat_stress_energy
#print axioms EMClassification.norm_flat_stress_trace_zero
#print axioms EMClassification.norm_frame_maxwell_component_price
