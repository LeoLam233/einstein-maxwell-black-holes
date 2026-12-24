import TOD4_SCHAUDER_ACTUAL_HOLDER_CUTOFF_R3
import TOD4_SCHAUDER_ACTUAL_NEWTON_FIXED_POINT_FROM_SOURCE_R2

/-! Cα arithmetic with the same physical local coefficient
fields and compactly cut products. Finite chart sums carry
an honest scalar bound including the supremum term. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

def ActualGraphLocalScalarHolderBound
    (U : Set SpaceModel) (α C : ℝ) (f : SpaceModel→ℝ) : Prop :=
  (∀ x∈U,|f x|≤C) ∧
  ∀ x∈U,∀ y∈U,|f x-f y|≤C*‖x-y‖^α

theorem actualGraph_local_scalar_Holder_product
    (U : Set SpaceModel) (α C D : ℝ) (hC : 0≤C) (hD : 0≤D)
    (f g : SpaceModel→ℝ)
    (F : ActualGraphLocalScalarHolderBound U α C f)
    (G : ActualGraphLocalScalarHolderBound U α D g) :
    ActualGraphLocalScalarHolderBound U α (2*C*D) (fun x=>f x*g x) := by
  constructor
  · intro x hx
    change |f x*g x|≤_
    rw [abs_mul]
    exact (mul_le_mul (F.1 x hx) (G.1 x hx) (abs_nonneg _) hC).trans (by nlinarith only [mul_nonneg hC hD])
  · intro x hx y hy
    change |f x*g x-f y*g y|≤_
    rw [show f x*g x-f y*g y=f x*(g x-g y)+(f x-f y)*g y by ring]
    have a := mul_le_mul (F.1 x hx) (G.2 x hx y hy) (abs_nonneg _) hC
    have b := mul_le_mul (F.2 x hx y hy) (G.1 y hy) (abs_nonneg _) (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _))
    exact ((abs_add_le _ _).trans (by simpa only [abs_mul] using add_le_add a b)).trans_eq (by ring)

theorem actualGraph_global_scalar_Holder_finite_sum
    {ι : Type*} (s : Finset ι) (α : ℝ) (F : ι→SpaceModel→ℝ) (C : ι→ℝ)
    (H : ∀ i∈s,actualNewtonScalarHolderBound α (C i) (F i)) :
    actualNewtonScalarHolderBound α (∑ i∈s,C i) (fun x=>∑ i∈s,F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [actualNewtonScalarHolderBound]
  | @insert a s ha IH =>
    have l := H a (Finset.mem_insert_self a s)
    have r := IH (fun i hi=>H i (Finset.mem_insert_of_mem hi))
    have e : (fun x=>∑ i∈insert a s,F i x)=F a+(fun x=>∑ i∈s,F i x) := by
      funext x
      simp only [Finset.sum_insert ha,Pi.add_apply]
    rw [e,Finset.sum_insert ha]
    exact actualNewton_scalar_Holder_add (F a) (fun x=>∑ i∈s,F i x) α (C a) (∑ i∈s,C i) l r

theorem actualGraph_global_scalar_Holder_scale
    (α C a : ℝ) (f : SpaceModel→ℝ) (F : actualNewtonScalarHolderBound α C f) :
    actualNewtonScalarHolderBound α (|a| * C) (fun x=>a*f x) := by
  constructor
  · intro x
    change |a*f x|≤_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (F.1 x) (abs_nonneg _)
  · intro x y
    change |a*f x-a*f y|≤_
    rw [←mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (F.2 x y) (abs_nonneg _)

theorem actualGraph_cut_local_scalarHolder_exists_price
    (U : Set SpaceModel) (α B M : ℝ) (hB : 0≤B) (hM : 0≤M)
    (χ f : SpaceModel→ℝ) (s : ∀ x∉U,χ x=0)
    (b : actualNewtonScalarHolderBound α B χ) (h : ActualGraphLocalScalarHolderBound U α M f) :
    ∃ C≥0,actualNewtonScalarHolderBound α C (fun x=>χ x*f x) :=
  ⟨B*M+B*M+B*M,by positivity,
    actualGraph_cutoff_Holder_local_to_global U χ f α B B M M hB hB hM hM s b.1 b.2 h.1 h.2⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_local_scalar_Holder_product
#print axioms EMClassification.Tod4.actualGraph_global_scalar_Holder_finite_sum
#print axioms EMClassification.Tod4.actualGraph_global_scalar_Holder_scale
#print axioms EMClassification.Tod4.actualGraph_cut_local_scalarHolder_exists_price
