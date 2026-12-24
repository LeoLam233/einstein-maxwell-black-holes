import C30RLead14SameFilledADMLorentzFamilyR3
import TOD4_GRAPH_ACTUAL_FILLING_ADM_COLLAR_INTERPOLATION_R2
import integration_tod3.SpinActualPositiveOrthonormalFrame

namespace EMClassification.Tod4
open Set Function Matrix
open Tod3.SpinClifford Tod3.StationaryTransform Tod3.ChartCovariance
open scoped BigOperators
noncomputable section

def c30rTod5ActualTimeSpatialBlock (a : ℝ) (h : Matrix Ix3 Ix3 ℝ) : Matrix Ix4 Ix4 ℝ :=
  fun i j=>Fin.cases (Fin.cases a (fun _=>0) j) (fun k=>Fin.cases 0 (h k) j) i

private theorem c30rTod5_time_block_determinant (a : ℝ) (h : Matrix Ix3 Ix3 ℝ) :
    (c30rTod5ActualTimeSpatialBlock a h).det=a*h.det := by
  let A := c30rTod5ActualTimeSpatialBlock a h
  change A.det=_
  have Z (j : Ix3) : A 0 j.succ=0 := rfl
  have W : A 0 0=a := rfl
  have S : A.submatrix Fin.succ Fin.succ=h := rfl
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp [Z,W,S]

private theorem c30rTod5_time_block_multiplication (a b : ℝ) (h k : Matrix Ix3 Ix3 ℝ) :
    c30rTod5ActualTimeSpatialBlock a h*c30rTod5ActualTimeSpatialBlock b k=
      c30rTod5ActualTimeSpatialBlock (a*b) (h*k) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply,Fin.sum_univ_succ,c30rTod5ActualTimeSpatialBlock]

private theorem c30rTod5_time_block_transpose (a : ℝ) (h : Matrix Ix3 Ix3 ℝ) :
    (c30rTod5ActualTimeSpatialBlock a h).transpose=c30rTod5ActualTimeSpatialBlock a h.transpose := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> rfl

private theorem c30rTod5_written_flat_time_block_reads_the_actual_Minkowski_pair
    (u v : SpaceTimeModel) :
    actualFillingPair4 (c30rTod5ActualTimeSpatialBlock (-1) 1) u v=graphMinkowskiPair u v := by
  unfold actualFillingPair4 graphMinkowskiPair
  rw [Fin.sum_univ_succ]
  have time : (∑ j : Ix4,c30rTod5ActualTimeSpatialBlock (-1) 1 0 j*u j)= -(u 0) := by
    rw [Fin.sum_univ_succ]
    simp [c30rTod5ActualTimeSpatialBlock]
  have space (i : Ix3) : (∑ j : Ix4,c30rTod5ActualTimeSpatialBlock (-1) 1 i.succ j*u j)=u i.succ := by
    rw [Fin.sum_univ_succ]
    simp [c30rTod5ActualTimeSpatialBlock,Matrix.one_apply]
  simp only [time,space,neg_mul]

/-- The written stationarity-preserving collar tensor and its true
lapse determine their own Lorentz frame. The statement applies to each
endpoint, a convex ADM collar switch and each shear of the very same
tensor. The time column stays temporal even if the stationary vector
does not. -/
theorem c30rTod5_positive_ADM_collar_slots_supply_the_original_tensor_its_exact_Lorentz_frame
    (a : ℝ) (h : Matrix Ix3 Ix3 ℝ) (Z : Ix3→ℝ) (μ : ℝ)
    (ha : 0<a) (sym : h.transpose=h)
    (pos : ∀ v : Ix3→ℝ,v≠0→0<spinPhysicalQuadratic h v) :
    let D := c30rTod5ActualTimeSpatialBlock (-a) h
    let G := actualFillingADMShiftMatrix D Z μ
    G.det<0 ∧ G.transpose=G ∧ (G⁻¹) 0 0= -1/a ∧
      ∃ F : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ u v,actualFillingPair4 G u v=graphMinkowskiPair (F u) (F v) := by
  intro D G
  let C := actualSpinCoframe h
  obtain ⟨Cgram,Cpos⟩ := actual_spin_coframe_gram_positive h
    (fun i j=>congrArg (fun b : Matrix Ix3 Ix3 ℝ=>b j i) sym) pos
  change C.transpose*C=h at Cgram
  change 0<C.det at Cpos
  have Hdet : h.det=C.det^2 := by rw [←Cgram,Matrix.det_mul,Matrix.det_transpose,pow_two]
  have Dneg : D.det<0 := by
    change (c30rTod5ActualTimeSpatialBlock (-a) h).det<0
    rw [c30rTod5_time_block_determinant,Hdet]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (sq_pos_of_pos Cpos)
  have DU : IsUnit D.det := isUnit_iff_ne_zero.mpr Dneg.ne
  have I : (D⁻¹) 0 0= -1/a := by
    have eq := congrArg (fun X : Matrix Ix4 Ix4 ℝ=>X 0 0) (Matrix.mul_nonsing_inv D DU)
    change (∑ j : Ix4,D 0 j*(D⁻¹) j 0)=(1:Matrix Ix4 Ix4 ℝ) 0 0 at eq
    rw [Fin.sum_univ_succ] at eq
    have W : D 0 0 = -a := rfl
    have Z (j : Ix3) : D 0 j.succ=0 := rfl
    simp only [W,Z,zero_mul,Finset.sum_const_zero,add_zero,Matrix.one_apply,ite_true] at eq
    apply (eq_div_iff ha.ne').mpr
    linarith only [eq]
  let B := c30rTod5ActualTimeSpatialBlock (Real.sqrt a) C
  let J := actualFillingADMShear Z μ
  let K := B*J
  let η := c30rTod5ActualTimeSpatialBlock (-1) 1
  have GG : G=J.transpose*D*J := by
    change 1 • (J.transpose*D*J)=J.transpose*D*J
    simp only [one_smul]
  have DB : B.transpose*η*B=D := by
    change (c30rTod5ActualTimeSpatialBlock (Real.sqrt a) C).transpose*
      c30rTod5ActualTimeSpatialBlock (-1) 1*c30rTod5ActualTimeSpatialBlock (Real.sqrt a) C=_
    rw [c30rTod5_time_block_transpose,c30rTod5_time_block_multiplication,
      c30rTod5_time_block_multiplication,Matrix.mul_one,Cgram]
    have t : Real.sqrt a * (-1)*Real.sqrt a= -a := by nlinarith only [Real.sq_sqrt ha.le]
    rw [t]
  have cong : G=K.transpose*η*K := by
    rw [GG,←DB,Matrix.transpose_mul]
    simp only [K,Matrix.mul_assoc]
  have dT := actualFilling_shift_same_true_density_and_inverse_time_slot D Z μ DU
  have dN : G.det=D.det := dT.1
  have gN : G.det<0 := by rw [dN]; exact Dneg
  have ii : (G⁻¹) 0 0=(D⁻¹) 0 0 := by
    simpa only [actualFillingADMSpatialShift,Fin.cases_zero,zero_mul,mul_zero,add_zero,sub_zero] using dT.2 0 0
  have Kin : IsUnit K.det := by
    apply isUnit_iff_ne_zero.mpr
    intro zero
    have good := gN
    rw [cong,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,zero,zero_mul,mul_zero] at good
    exact (lt_irrefl (0:ℝ)) good
  obtain ⟨F,Fr⟩ := c30rLead14_written_nonsingular_matrix_is_its_own_continuous_coordinate_equiv K Kin
  refine ⟨gN,?_,ii.trans I,F,?_⟩
  · have Dsym : D.transpose=D := by
      change (c30rTod5ActualTimeSpatialBlock (-a) h).transpose=c30rTod5ActualTimeSpatialBlock (-a) h
      rw [c30rTod5_time_block_transpose,sym]
    rw [GG,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,Dsym,Matrix.mul_assoc]
  · intro u v
    rw [cong,actualFilling_matrix_pair_same_congruence,Fr,Fr]
    exact c30rTod5_written_flat_time_block_reads_the_actual_Minkowski_pair _ _

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_positive_ADM_collar_slots_supply_the_original_tensor_its_exact_Lorentz_frame
