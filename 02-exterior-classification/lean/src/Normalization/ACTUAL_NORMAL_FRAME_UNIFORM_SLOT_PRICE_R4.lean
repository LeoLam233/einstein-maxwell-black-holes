import TOD2_NORM_ACTUAL_DETERMINISTIC_FRAME_FROM_PHASE_R2

/-! Uniform, genuine pointwise slot bounds for the very
normal frame used in the manuscript. The near-null limit
has no inverse lapse loss: β and N stay bounded away
from zero even though f tends to zero. -/
namespace EMClassification
open Matrix Tod4
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4670
set_option maxHeartbeats 3960000

theorem norm_stationary_normal_FourMatrix_transform_price
    (F J:FourMatrix) (C A:ℝ) (c0:0≤C) (a0:0≤A)
    (f:∀i j,|F i j|≤C) (a:∀i j,|J i j|≤A) (i j:Ix4) :
    |(Jᵀ*F*J) i j|≤16*A^2*C := by
  have p (k l:Ix4) : |J l i*F l k*J k j|≤A*C*A := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (a l i) (f l k) (abs_nonneg _) a0) (a k j)
      (abs_nonneg _) (mul_nonneg a0 c0)
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  simp_rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have s := Finset.sum_le_sum (s:=Finset.univ) (fun k (_:k∈Finset.univ)=>
    (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun l (_:l∈Finset.univ)=>p k l)))
  refine s.trans_eq ?_
  simp
  ring

theorem norm_actual_true_stationary_normal_frame_uniform_values
    (f ε : ℝ) (b : Ix3→ℝ) (h : Matrix Ix3 Ix3 ℝ)
    (f0 : 0<f) (e0 : 0≤ε) (e1 : ε≤1/720)
    (hSym : hᵀ=h) (B : (1/2:ℝ)≤b 2)
    (hh : ∀i j:Ix3,|h i j-(if i=j then (1:ℝ) else 0)|≤ε)
    (hq : ∀i:Fin 2,|b i.castSucc/b (2:Ix3)|≤ε) :
    let β := normActualFixedSpatialShiftLength h b
    let Y := normActualFixedSpatialUnitShift h b
    let N := normActualFixedSpatialLapse f h b
    let M := normGramPositiveInverseRootAt (normActualStationaryGramCoordinates h b)
    let e := normTransverseActualOrthoBasis b M
    let J := normOriginalStationaryFrameColumns Y (e 0) (e 1)
    let A := J*normStationaryTimeToUnitNormal N β
    (1/4:ℝ)≤N ∧ (∀i:Ix3,|Y i|≤2) ∧ (∀i j:Ix4,|A i j|≤64) := by
  intro β Y N M e J A
  have en : ε≤(1:ℝ)/48 := e1.trans (by norm_num)
  have bSmall (i j:Ix3) : |h i j-(if i=j then (1:ℝ) else 0)|≤1/12 :=
    (hh i j).trans (en.trans (by norm_num))
  obtain ⟨_,_,_,bL,b0,n0,n2,_,_,geom,mPrice,_,_,_,_,_⟩ :=
    norm_actual_fixed_stationary_frame_from_same_phase f ε b h f0 e0 en hSym B hh hq
  have nb : β≤N := by nlinarith only [b0,n0,n2,f0]
  have nL : (1/4:ℝ)≤N := bL.trans nb
  have gY : normOriginalSpatialPair h Y Y=1 := by
    have d := (congrArg (fun G:FourMatrix=>G 1 1) geom).symm
    unfold Y
    simp [normTwistGram,normOriginalStationaryFrameColumns,normOriginalStationaryMetricBlock,
      normOriginalSpatialPair,Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec,dotProduct,
      Fin.sum_univ_succ] at d ⊢
    linear_combination d
  have ySum := norm_actual_spatial_quadratic_positive_near_identity h bSmall Y
  change (3:ℝ)/4*(∑i:Ix3,Y i^2)≤normOriginalSpatialPair h Y Y at ySum
  rw [gY] at ySum
  have Yb (i:Ix3) : |Y i|≤2 := by
    have a : (Y i)^2≤∑j:Ix3,Y j^2 :=
      Finset.single_le_sum (fun j _=>sq_nonneg (Y j)) (Finset.mem_univ i)
    by_contra! g
    have Q : |Y i|^2=(Y i)^2 := sq_abs _
    nlinarith only [a,g,Q,ySum]
  have Mb (i j:Fin 2) : |M i j|≤2 := by
    have a := (mPrice i j).trans (mul_le_mul_of_nonneg_left e1 (by norm_num : (0:ℝ)≤180))
    have I : |(1:TransverseMatrix) i j|≤1 := by
      by_cases h:i=j <;> simp [Matrix.one_apply,h]
    have x := (abs_add_le (M i j-(1:TransverseMatrix) i j) ((1:TransverseMatrix) i j)).trans (add_le_add a I)
    rw [sub_add_cancel] at x
    linarith only [x]
  have Sb (i:Fin 2) (j:Ix3) : |normTransverseActualHorizontal b i j|≤1 := by
    unfold normTransverseActualHorizontal
    have iN : i.castSucc≠(2:Ix3) := by fin_cases i <;> decide
    by_cases jn:j=2
    · subst j
      simp only [iN.symm,ite_false,ite_true,mul_one,zero_sub,abs_neg]
      exact (hq i).trans (e1.trans (by norm_num))
    · simp only [jn,ite_false,mul_zero,sub_zero]
      split <;> norm_num
  have Eb (i:Fin 2) (j:Ix3) : |e i j|≤4 := by
    unfold e normTransverseActualOrthoBasis
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑_k:Fin 2,(2:ℝ)*1 := Finset.sum_le_sum fun k _=>by
        rw [abs_mul]
        exact mul_le_mul (Mb i k) (Sb k j) (abs_nonneg _) (by norm_num)
      _=4 := by norm_num
  have Jb (i j:Ix4) : |J i j|≤4 := by
    refine Fin.cases ?_ (fun i=>?_) i
    · fin_cases j <;> norm_num [J,normOriginalStationaryFrameColumns]
    · fin_cases j
      · change |(0:ℝ)|≤4
        norm_num
      · change |Y i|≤4
        exact (Yb i).trans (by norm_num)
      · exact Eb 0 i
      · exact Eb 1 i
  have R : |β/N|≤1 := by
    rw [abs_div,abs_of_pos b0,abs_of_pos n0]
    exact (div_le_one₀ n0).mpr nb
  have inv : |N⁻¹|≤4 := by
    rw [abs_of_pos (inv_pos.mpr n0),inv_eq_one_div,div_le_iff₀ n0]
    linarith only [nL]
  have Nb (i j:Ix4) : |normStationaryTimeToUnitNormal N β i j|≤4 := by
    fin_cases i <;> fin_cases j <;> norm_num [normStationaryTimeToUnitNormal] <;>
      first | simpa only [abs_inv] using inv | simpa only [neg_div,abs_neg] using R.trans (show (1:ℝ)≤4 by norm_num)
  refine ⟨nL,Yb,fun i j=>?_⟩
  unfold A
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _≤∑_k:Ix4,(4:ℝ)*4 := Finset.sum_le_sum fun k _=>by
      rw [abs_mul]
      exact mul_le_mul (Jb i k) (Nb k j) (abs_nonneg _) (by norm_num)
    _=64 := by norm_num

end
end EMClassification
#print axioms EMClassification.norm_stationary_normal_FourMatrix_transform_price
#print axioms EMClassification.norm_actual_true_stationary_normal_frame_uniform_values
