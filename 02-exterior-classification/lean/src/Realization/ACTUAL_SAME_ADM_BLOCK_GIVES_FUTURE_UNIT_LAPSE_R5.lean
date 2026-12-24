import TOD2_REALIZATION_ACTUAL_CONSTANT_TIME_NATIVE_SECOND_FUNDAMENTAL_STATIONARY_R4

/-! The exact ADM normal is constructed from the same written spatial
block. Its conormal has the original affine clock as its only row. -/
namespace EMClassification.ConverseGlue
open Set Matrix Function
open scoped ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "E" => SpaceTimeModel
local notation "Mat4" => Matrix Ix4 Ix4 ℝ

def originalActualADMSpatialBlock (G:Mat4):Matrix Ix3 Ix3 ℝ := fun i j=>G i.succ j.succ
def originalActualADMMixedColumn (G:Mat4):Ix3→ℝ := fun i=>G i.succ 0
def originalActualADMShift (G:Mat4):Ix3→ℝ :=
  (originalActualADMSpatialBlock G)⁻¹ *ᵥ originalActualADMMixedColumn G
def originalActualADMSquaredLapse (G:Mat4) : ℝ :=
  -G 0 0+∑i:Ix3,G 0 i.succ*originalActualADMShift G i
def originalActualADMNormal (G:Mat4) : E :=
  WithLp.toLp 2 (Fin.cases (Real.sqrt (originalActualADMSquaredLapse G))⁻¹
    (fun i:Ix3=> -originalActualADMShift G i/Real.sqrt (originalActualADMSquaredLapse G)))

theorem original_actual_same_ADM_shift_solves_true_spatial_block
    (G:Mat4) (D:IsUnit (originalActualADMSpatialBlock G).det) :
    (originalActualADMSpatialBlock G) *ᵥ originalActualADMShift G=originalActualADMMixedColumn G := by
  unfold originalActualADMShift
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ D,Matrix.one_mulVec]

theorem original_actual_same_ADM_normal_has_exact_clock_conormal_and_norm
    (G:Mat4) (S:G.transpose=G) (D:IsUnit (originalActualADMSpatialBlock G).det)
    (Q:0<originalActualADMSquaredLapse G) :
    let N:=originalActualADMNormal G
    let L:=Real.sqrt (originalActualADMSquaredLapse G)
    (∀j:Ix4,(∑i:Ix4,G i j*N i)=(if j=0 then -L else 0)) ∧
    chartB (fun _=>G) 0 N N= -1 ∧
    ∀u:E,chartB (fun _=>G) 0 N u= -L*(axisRead 0 u) := by
  intro N L
  have L0 : 0<L:=Real.sqrt_pos.mpr Q
  have L2:L^2=originalActualADMSquaredLapse G:=Real.sq_sqrt Q.le
  have A (a b:Ix4):G a b=G b a:=(congrArg (fun M:Mat4=>M b a) S)
  let β:=originalActualADMShift G
  have T : N 0=L⁻¹:=rfl
  have U (i:Ix3):N i.succ= -β i/L:=rfl
  have R (j:Ix3):∑i:Ix3,G i.succ j.succ*β i=G 0 j.succ:=by
    have H:=congrFun (original_actual_same_ADM_shift_solves_true_spatial_block G D) j
    change (∑i:Ix3,G j.succ i.succ*β i)=G j.succ 0 at H
    calc
      _=(∑i:Ix3,G j.succ i.succ*β i):=Finset.sum_congr rfl (fun i _=>congrArg (·*β i) (A i.succ j.succ))
      _=G j.succ 0:=H
      _=_:=A _ _
  have lower (j:Ix4):(∑i:Ix4,G i j*N i)=(if j=0 then -L else 0):=by
    refine Fin.cases ?_ (fun a=>?_) j
    · rw [Fin.sum_univ_succ,T]
      simp only [U,ite_true]
      have H : (∑i:Ix3,G i.succ 0*(-β i/L))=-(∑i:Ix3,G 0 i.succ*β i)/L:=by
        calc
          _=(∑i:Ix3, -(G 0 i.succ*β i)*L⁻¹):=
            Finset.sum_congr rfl (fun i _=>by rw [A i.succ 0]; simp only [div_eq_mul_inv]; ring)
          _=_:=by rw [←Finset.sum_mul,Finset.sum_neg_distrib,div_eq_mul_inv]
      rw [H]
      have B : L^2=-G 0 0+∑i:Ix3,G 0 i.succ*β i:=L2
      field_simp [L0.ne']
      linarith only [B]
    · rw [Fin.sum_univ_succ,T]
      simp only [U,Fin.succ_ne_zero,ite_false]
      have H : (∑i:Ix3,G i.succ a.succ*(-β i/L))=-(∑i:Ix3,G i.succ a.succ*β i)/L:=by
        calc
          _=(∑i:Ix3, -(G i.succ a.succ*β i)*L⁻¹):=
            Finset.sum_congr rfl (fun i _=>by simp only [div_eq_mul_inv]; ring)
          _=_:=by rw [←Finset.sum_mul,Finset.sum_neg_distrib,div_eq_mul_inv]
      rw [H,R]
      ring
  have read (u:E) : chartB (fun _=>G) 0 N u= -L*(axisRead 0 u) := by
    rw [chartB_eval,Finset.sum_comm]
    calc
      _=∑j:Ix4,(∑i:Ix4,G i j*N i)*u j:=by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _=>by ring)
      _=_:=by simp [lower,axisRead]
  refine ⟨lower,?_,read⟩
  rw [read]
  change -L*N 0= -1
  rw [T,neg_mul,mul_inv_cancel₀ L0.ne']

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_same_ADM_shift_solves_true_spatial_block
#print axioms EMClassification.ConverseGlue.original_actual_same_ADM_normal_has_exact_clock_conormal_and_norm
