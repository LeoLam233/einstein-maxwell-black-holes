import TOD4_GRAPH_ACTUAL_FILLING_GLOBAL_VARIATIONAL_SLOTS_R6

/-! Assemble the original chart-wise principal matrices as one measured
operator on the actual finite gradient slots of the filling. Finite
rank-one expressions retain all off-diagonal entries of each chart. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι]

def actualFillingBlockRank (k : ι) (i j : Ix3) :
    ActualFillingGradientSlots ι→L[ℝ]ActualFillingGradientSlots ι := by
  classical
  exact (EuclideanSpace.proj (k,j)).smulRight (EuclideanSpace.single (k,i) (1:ℝ))

def actualFillingBlockOperator (a : ι→Matrix Ix3 Ix3 ℝ) :
    ActualFillingGradientSlots ι→L[ℝ]ActualFillingGradientSlots ι :=
  ∑ k : ι,∑ i : Ix3,∑ j : Ix3,a k i j • actualFillingBlockRank k i j

theorem actualFilling_actual_block_operator_read (a : ι→Matrix Ix3 Ix3 ℝ)
    (v : ActualFillingGradientSlots ι) :
    actualFillingBlockOperator a v=actualFillingBlockCoeffApply a v := by
  classical
  apply PiLp.ext
  rintro ⟨ℓ,h⟩
  have R (k : ι) (i j : Ix3) :
      (actualFillingBlockRank k i j v) (ℓ,h)=
        if (ℓ,h)=(k,i) then v (k,j) else 0 := by
    rw [actualFillingBlockRank,ContinuousLinearMap.smulRight_apply]
    change v (k,j)*(EuclideanSpace.single (k,i) (1:ℝ)) (ℓ,h)=_
    rw [show (EuclideanSpace.single (k,i) (1:ℝ)) (ℓ,h)=
      (if (ℓ,h)=(k,i) then 1 else 0) from PiLp.single_apply (p:=2) (ι:=ι×Ix3) (𝕜:=ℝ) (k,i) 1 (ℓ,h)]
    split <;> simp
  change (EuclideanSpace.proj (ℓ,h)) (actualFillingBlockOperator a v)=_
  simp only [actualFillingBlockOperator,_root_.sum_apply,_root_.smul_apply,map_sum,map_smul,smul_eq_mul]
  change (∑ k : ι,∑ i : Ix3,∑ j : Ix3,a k i j*(actualFillingBlockRank k i j v) (ℓ,h))=
    ∑ j : Ix3,a ℓ h j*v (ℓ,j)
  simp_rw [R,Prod.mk.injEq]
  rw [Finset.sum_eq_single ℓ]
  · rw [Finset.sum_eq_single h]
    · simp
    · intro i _ ihn
      have hn : h≠i := Ne.symm ihn
      simp [hn]
    · simp
  · intro k _ kln
    have ln : ℓ≠k := Ne.symm kln
    simp [ln]
  · simp

theorem actualFilling_actual_block_operator_measurable {B : Type*} [MeasurableSpace B]
    (a : B→ι→Matrix Ix3 Ix3 ℝ) (me : ∀ k i j,Measurable (fun x=>a x k i j)) :
    Measurable (fun x=>actualFillingBlockOperator (a x)) := by
  unfold actualFillingBlockOperator
  exact Finset.measurable_sum _ (fun k _=>Finset.measurable_sum _ (fun i _=>
    Finset.measurable_sum _ (fun j _=>(me k i j).smul measurable_const)))

theorem actualFilling_actual_block_operator_norm (a : ι→Matrix Ix3 Ix3 ℝ) (C : ℝ)
    (bound : ∀ k i j,|a k i j|≤C) :
    ‖actualFillingBlockOperator a‖≤
      C*∑ k : ι,∑ i : Ix3,∑ j : Ix3,‖actualFillingBlockRank k i j‖ := by
  unfold actualFillingBlockOperator
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _=>?_))
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=>?_))
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>?_))
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (bound k i j) (norm_nonneg _)

theorem actualFilling_actual_block_operator_elliptic
    (a : ι→Matrix Ix3 Ix3 ℝ) (κ : ℝ)
    (ell : ∀ k : ι,∀ v : Ix3→ℝ,κ*(∑ i : Ix3,(v i)^2)≤
      ∑ i : Ix3,∑ j : Ix3,a k i j*v j*v i)
    (v : ActualFillingGradientSlots ι) :
    κ*‖v‖^2≤ inner ℝ (actualFillingBlockOperator a v) v := by
  rw [actualFilling_actual_block_operator_read]
  exact actualFilling_actual_block_ellipticity a κ ell v

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_actual_block_operator_read
#print axioms EMClassification.Tod4.actualFilling_actual_block_operator_measurable
#print axioms EMClassification.Tod4.actualFilling_actual_block_operator_norm
#print axioms EMClassification.Tod4.actualFilling_actual_block_operator_elliptic
