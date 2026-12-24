import TOD4_SCHAUDER_ACTUAL_HOLDER_SCALAR_ARITHMETIC_R2
import TOD4_SCHAUDER_ACTUAL_SPATIAL_NORMALIZATION_R2

/-! The same spatial scaling gives finite Cα prices for the
lower source and the actual zeroth/first graph jet. The
supremum is retained even when r^α is small. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_Holder_local_mono_constant
    (U : Set SpaceModel) (α C C' : ℝ) (hC : C≤C') (f : SpaceModel→ℝ)
    (F : ActualGraphLocalScalarHolderBound U α C f) :
    ActualGraphLocalScalarHolderBound U α C' f := by
  exact ⟨fun x hx=>(F.1 x hx).trans hC,
    fun x hx y hy=>(F.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (norm_nonneg _) _))⟩

theorem actualGraph_Holder_local_scalar_scaled
    (U : Set SpaceModel) (α C a : ℝ) (f : SpaceModel→ℝ)
    (F : ActualGraphLocalScalarHolderBound U α C f) :
    ActualGraphLocalScalarHolderBound U α (|a| * C) (fun x=>a*f x) := by
  refine ⟨fun x hx=>?_,fun x hx y hy=>?_⟩
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (F.1 x hx) (abs_nonneg _)
  · rw [←mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (F.2 x hx y hy) (abs_nonneg _)

theorem actualGraph_Holder_local_scalar_sum
    (U : Set SpaceModel) (α : ℝ) {ι : Type*} (s : Finset ι) (C : ι→ℝ)
    (f : ι→SpaceModel→ℝ) (F : ∀ i∈s,ActualGraphLocalScalarHolderBound U α (C i) (f i)) :
    ActualGraphLocalScalarHolderBound U α (∑ i∈s,C i) (fun x=>∑ i∈s,f i x) := by
  refine ⟨fun x hx=>?_,fun x hx y hy=>?_⟩
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i hi=>(F i hi).1 x hx))
  · rw [←Finset.sum_sub_distrib,Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i hi=>(F i hi).2 x hx y hy))

theorem actualGraph_Holder_local_scalar_along_affine
    (U O : Set SpaceModel) (a : SpaceModel→SpaceModel) (f : SpaceModel→ℝ)
    (c d α : ℝ) (c₀ : 0≤c) (d₀ : 0≤d) (α₀ : 0≤α)
    (s : MapsTo a O U) (l : ∀ x y,‖a x-a y‖≤d*‖x-y‖)
    (F : ActualGraphLocalScalarHolderBound U α c f) :
    ActualGraphLocalScalarHolderBound O α (c*(1+d^α)) (f∘a) := by
  have t : 0≤d^α := Real.rpow_nonneg d₀ _
  refine ⟨fun x hx=>?_,fun x hx y hy=>?_⟩
  · exact (F.1 _ (s hx)).trans (by nlinarith only [mul_nonneg c₀ t])
  · have h := (F.2 _ (s hx) _ (s hy)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (l x y) α₀) c₀)
    rw [Real.mul_rpow d₀ (norm_nonneg _)] at h
    exact h.trans (by
      have p : 0≤‖x-y‖^α := Real.rpow_nonneg (norm_nonneg _) _
      nlinarith only [mul_nonneg c₀ p])

theorem actualGraph_Holder_local_congruence
    (O : Set SpaceModel) (α C M : ℝ) (C₀ : 0≤C) (M₀ : 0≤M)
    (P : Matrix Ix3 Ix3 ℝ) (p : ∀ i j,|P i j|≤M)
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ)
    (AH : ∀ i j,ActualGraphLocalScalarHolderBound O α C (fun x=>A x i j)) :
    ∀ i j,ActualGraphLocalScalarHolderBound O α (9*M^2*C) (fun x=>(P.transpose*A x*P) i j) := by
  intro i j
  refine ⟨fun x hx=>actualGraph_normalized_spatial_congruence_price (A x) P C M C₀ M₀
    (fun k l=>(AH k l).1 x hx) p i j,?_⟩
  intro x hx y hy
  rw [show (P.transpose*A x*P) i j-(P.transpose*A y*P) i j=
    (P.transpose*(A x-A y)*P) i j by
      have e : P.transpose*A x*P-P.transpose*A y*P=P.transpose*(A x-A y)*P := by noncomm_ring
      exact congrArg (fun B : Matrix Ix3 Ix3 ℝ=>B i j) e]
  exact (actualGraph_normalized_spatial_congruence_price (A x-A y) P (C*‖x-y‖^α) M
    (mul_nonneg C₀ (Real.rpow_nonneg (norm_nonneg _) _)) M₀
    (fun k l=>(AH k l).2 x hx y hy) p i j).trans_eq (by ring)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_Holder_local_mono_constant
#print axioms EMClassification.Tod4.actualGraph_Holder_local_scalar_scaled
#print axioms EMClassification.Tod4.actualGraph_Holder_local_scalar_sum
#print axioms EMClassification.Tod4.actualGraph_Holder_local_scalar_along_affine
#print axioms EMClassification.Tod4.actualGraph_Holder_local_congruence
