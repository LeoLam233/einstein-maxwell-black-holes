import TOD4_TOD5_S1_ACTUAL_THE_SAME_SHORT_CLASS_FORCES_THE_FULL_LABELLED_OVERLAP_OF_TWO_LARGER_ORIGINAL_TEMPORAL_PRODUCTS_R3
import TOD4_TOD5_S1_ACTUAL_THE_WEAK_HEIGHT_GOES_THROUGH_ITS_SAME_ORIGINAL_LABEL_ON_EACH_TRUE_SELECTED_CUT_FIBRE

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A true compact old-cut representative of a short class
appears in any actual larger temporal product for that
class at its own physical clock value. It need not be the
chosen center of that product. -/
theorem actualS1_any_retained_representative_of_a_short_class_is_at_its_own_true_height_in_the_same_larger_temporal_product
    {X : Type*} [TopologicalSpace X] (τ : X→ℝ)
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (D : ActualS1ShortLocalFlowData U φ r)
    (clk : ∀ x∈U,∀ s∈Icc (-r) r,τ (φ (s,x))=τ x+s)
    (f : ℝ→X) (a : ℝ) (aU : f a∈U) (fa : τ (f a)=a)
    (move : ∀ t∈Ioo (-r) r,φ (t,f a)=f (a+t)) (x : U) :
    let R := actualS1ShortLocalFlowSetoid U φ r D
    Quotient.mk R ⟨f a,aU⟩=Quotient.mk R x→
      τ x.val∈Ioo (a-r) (a+r)∧f (τ x.val)=x.val := by
  intro R Q
  obtain ⟨s,S',E⟩ : ∃ s∈Icc (-r) r,φ (s,f a)=x.val := Quotient.exact Q
  have B : s∈Icc (-(2*r)) (2*r) := ⟨by linarith only [D.positive,S'.1],by linarith only [D.positive,S'.2]⟩
  have L : s∈Ioo (-r) r := abs_lt.mp (D.nonreturn _ aU _ x.property _ B E)
  have K := clk _ aU s S'
  rw [E,fa] at K
  refine ⟨⟨by linarith only [K,L.1],by linarith only [K,L.2]⟩,?_⟩
  calc
    f (τ x.val)=f (a+s) := congrArg f K
    _=φ (s,f a) := (move s L).symm
    _=x.val := E

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_any_retained_representative_of_a_short_class_is_at_its_own_true_height_in_the_same_larger_temporal_product

