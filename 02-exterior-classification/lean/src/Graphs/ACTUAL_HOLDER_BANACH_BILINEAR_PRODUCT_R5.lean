import TOD4_GRAPH_ACTUAL_HOLDER_BANACH_PRODUCT
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! The closure carrier used by the genuine implicit-function
problem has a continuous bilinear multiplication. Its norm is
the same max of the physical value and the off-diagonal quote,
and the actual coefficient bound is two. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology BoundedContinuousFunction
noncomputable section
variable {X : Type*} [MetricSpace X]

theorem actualGraphHolderPair_ext_value (α : ℝ) (p q : actualGraphHolderSubmodule X α)
    (h : ∀ x,p.val.1 x=q.val.1 x) : p=q := by
  apply Subtype.ext
  apply Prod.ext
  · exact BoundedContinuousFunction.ext h
  · apply BoundedContinuousFunction.ext
    intro x
    rw [actualGraphHolder_compatible_quotient_read X α p x,
      actualGraphHolder_compatible_quotient_read X α q x,h x.val.1,h x.val.2]

theorem actualGraphHolderPair_product_norm (α : ℝ)
    (p q : actualGraphHolderSubmodule X α) :
    ‖actualGraphHolderPairMul α p q‖≤2*‖p‖*‖q‖ := by
  let W := actualGraphHolderPairMul α p q
  have p₁ : ‖p.val.1‖≤‖p‖ := le_max_left _ _
  have p₂ : ‖p.val.2‖≤‖p‖ := le_max_right _ _
  have q₁ : ‖q.val.1‖≤‖q‖ := le_max_left _ _
  have q₂ : ‖q.val.2‖≤‖q‖ := le_max_right _ _
  have Q : 0≤2*‖p‖*‖q‖ := by positivity
  change ‖W.val‖≤_
  rw [Prod.norm_def,max_le_iff]
  constructor
  · apply (BoundedContinuousFunction.norm_le Q).mpr
    intro x
    rw [actualGraphHolderPairMul_reads_same_value α p q x,norm_mul]
    have b := mul_le_mul (p.val.1.norm_coe_le_norm x |>.trans p₁)
      (q.val.1.norm_coe_le_norm x |>.trans q₁) (norm_nonneg _) (norm_nonneg p)
    exact b.trans (by nlinarith only [mul_nonneg (norm_nonneg p) (norm_nonneg q)])
  · apply (BoundedContinuousFunction.norm_le Q).mpr
    intro x
    rw [actualGraphHolderPairMul_reads_same_quotient]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have a := mul_le_mul ((p.val.1.norm_coe_le_norm x.val.1).trans p₁)
      ((q.val.2.norm_coe_le_norm x).trans q₂) (norm_nonneg _) (norm_nonneg p)
    have b := mul_le_mul ((p.val.2.norm_coe_le_norm x).trans p₂)
      ((q.val.1.norm_coe_le_norm x.val.2).trans q₁) (norm_nonneg _) (norm_nonneg p)
    exact (add_le_add a b).trans_eq (by ring)

theorem actualGraphHolderPair_product_bilinear (α : ℝ) :
    IsBoundedBilinearMap ℝ
      (fun p : actualGraphHolderSubmodule X α × actualGraphHolderSubmodule X α =>
        actualGraphHolderPairMul α p.1 p.2) := by
  constructor
  · intro p q r
    apply actualGraphHolderPair_ext_value
    intro x
    change (p.val.1 x+q.val.1 x)*r.val.1 x=p.val.1 x*r.val.1 x+q.val.1 x*r.val.1 x
    ring
  · intro a p r
    apply actualGraphHolderPair_ext_value
    intro x
    change (a*p.val.1 x)*r.val.1 x=a*(p.val.1 x*r.val.1 x)
    ring
  · intro p q r
    apply actualGraphHolderPair_ext_value
    intro x
    change p.val.1 x*(q.val.1 x+r.val.1 x)=p.val.1 x*q.val.1 x+p.val.1 x*r.val.1 x
    ring
  · intro a p q
    apply actualGraphHolderPair_ext_value
    intro x
    change p.val.1 x*(a*q.val.1 x)=a*(p.val.1 x*q.val.1 x)
    ring
  · exact ⟨2,by norm_num,actualGraphHolderPair_product_norm α⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphHolderPair_product_norm
#print axioms EMClassification.Tod4.actualGraphHolderPair_product_bilinear
