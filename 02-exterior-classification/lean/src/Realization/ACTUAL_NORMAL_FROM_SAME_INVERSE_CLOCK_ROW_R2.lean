
import TOD2_REALIZATION_ACTUAL_CONSTANT_TIME_NATIVE_SECOND_FUNDAMENTAL_STATIONARY_R4
import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2

/-! The true normal of an affine stationary slice is the raised
negative clock covector normalized with the same inverse metric. -/
namespace EMClassification.ConverseGlue
open Set Matrix Function
open scoped ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1740000
local notation "E" => SpaceTimeModel
local notation "Mat4" => Matrix Ix4 Ix4 ℝ

def originalActualInverseClockLapse (G:Mat4) : ℝ:= (Real.sqrt (-(G⁻¹ 0 0)))⁻¹

def originalActualInverseClockNormal (G:Mat4) : E:=
  WithLp.toLp 2 (fun i:Ix4=> -originalActualInverseClockLapse G*(G⁻¹ 0 i))

theorem original_actual_inverse_clock_true_normal_and_lowered_row
    (G:Mat4) (D:IsUnit G.det) (H:(G⁻¹) 0 0<0) :
    let N:=originalActualInverseClockNormal G
    let L:=originalActualInverseClockLapse G
    0<L ∧
    (∀j:Ix4,∑i:Ix4,G i j*N i=if j=0 then -L else 0) ∧
    (∀v:E,chartB (fun _=>G) 0 N v= -L*(axisRead 0 v)) ∧
    chartB (fun _=>G) 0 N N= -1 ∧ 0<axisRead 0 N := by
  intro N L
  let s:=Real.sqrt (-(G⁻¹ 0 0))
  have s₀:0<s:=Real.sqrt_pos.mpr (neg_pos.mpr H)
  have L₀:0<L:=inv_pos.mpr s₀
  have S:s^2= -(G⁻¹ 0 0):=Real.sq_sqrt (neg_pos.mpr H).le
  have A (i:Ix4):N i= -L*(G⁻¹ 0 i):=rfl
  have R (j:Ix4):(∑i:Ix4,G i j*N i)=(if j=0 then -L else 0):=by
    have I : (∑i:Ix4,G⁻¹ 0 i*G i j)=(1:Mat4) 0 j:=
      congrArg (fun W:Mat4=>W 0 j) (Matrix.nonsing_inv_mul G D)
    calc
      _=∑i:Ix4,-L*(G⁻¹ 0 i*G i j):=Finset.sum_congr rfl (fun i _=>by rw [A]; ring)
      _= -L*(if 0=j then 1 else 0):=by rw [←Finset.mul_sum,I,Matrix.one_apply]
      _=_:=by by_cases J:j=0 <;> simp [J,eq_comm]
  have read (v:E):chartB (fun _=>G) 0 N v= -L*(axisRead 0 v):=by
    rw [chartB_eval,Finset.sum_comm]
    calc
      _=∑j:Ix4,(∑i:Ix4,G i j*N i)*v j:=by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _=>by ring)
      _=_:=by simp [R,axisRead]
  have P : axisRead 0 N=s:=by
    change -s⁻¹*(G⁻¹ 0 0)=s
    rw [show G⁻¹ 0 0= -s^2 by linarith only [S]]
    field_simp [s₀.ne']
  refine ⟨L₀,R,read,?_,P.symm ▸ s₀⟩
  rw [read,P]
  change -s⁻¹*s= -1
  rw [neg_mul,inv_mul_cancel₀ s₀.ne']

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_inverse_clock_true_normal_and_lowered_row
