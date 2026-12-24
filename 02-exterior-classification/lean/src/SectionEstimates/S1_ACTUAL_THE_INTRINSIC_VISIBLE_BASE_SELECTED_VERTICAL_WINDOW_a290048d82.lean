import TOD4_TOD5_S1_ACTUAL_CLOSED_VISIBLE_BASE_IS_EXACTLY_THE_CLOSURE_OF_ITS_POSITIVE_GAP_IN_THE_SAME_REAL_TRANSVERSE_WINDOW_R2
import TOD4_S1_ACTUAL_SHORT_VERTICAL_QUOTIENT_NO_GLOBAL_FLOW

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A larger genuine vertical product is permitted to leave the
small quotient source U. The strict no-long-return property
applies only if its actual endpoint belongs to U. A smaller
central real window witnesses every positive visible gap. -/
theorem actualS1_actual_visible_short_quotient_class_reads_its_true_larger_window_and_inner_visibility
    {X Y : Type*} [TopologicalSpace X] (U : Set X) (φ : ℝ×X→X) (r : ℝ)
    (A : ActualS1ShortLocalFlowData U φ r) (D : Set X)
    (e : ℝ×Y→X) (a d : ℝ) (dr : d≤r) (lo hi : Y→ℝ)
    (loT : ∀ y,lo y∈Ioo (a-d) (a+d)) (hiT : ∀ y,hi y∈Ioo (a-d) (a+d))
    (center : ∀ y,e (a,y)∈U)
    (inner : ∀ y t,t∈Ioo (-d) d→e (a+t,y)∈U)
    (move : ∀ y t,t∈Ioo (-r) r→φ (t,e (a,y))=e (a+t,y))
    (visible : ∀ y t,t∈Ioo (-r) r→(e (a+t,y)∈D↔lo y<a+t∧a+t<hi y)) :
    let R := actualS1ShortLocalFlowSetoid U φ r A
    let p : U→Quotient R := Quotient.mk R
    let j : Y→U := fun y=>⟨e (a,y),center y⟩
    ∀ y,p (j y)∈p '' (Subtype.val ⁻¹' D) ↔ lo y<hi y := by
  intro R p j y
  constructor
  · rintro ⟨v,V,E⟩
    obtain ⟨t,T,H⟩ : ∃ t∈Icc (-r) r,φ (t,e (a,y))=v.val := Quotient.exact E.symm
    have Tr : t∈Icc (-(2*r)) (2*r) :=
      ⟨by linarith only [A.positive,T.1],by linarith only [A.positive,T.2]⟩
    have Tr' : t∈Ioo (-r) r := abs_lt.mp (A.nonreturn _ (center y) v.val v.property t Tr H)
    have P : e (a+t,y)∈D := by
      rw [←move y t Tr',H]
      exact V
    have Q := (visible y t Tr').mp P
    exact Q.1.trans Q.2
  · intro L
    obtain ⟨b,B,C⟩ := exists_between L
    let t := b-a
    have T : t∈Ioo (-d) d :=
      ⟨by dsimp [t]; linarith only [(loT y).1,B],by dsimp [t]; linarith only [(hiT y).2,C]⟩
    have Tr : t∈Ioo (-r) r := ⟨(neg_le_neg dr).trans_lt T.1,T.2.trans_le dr⟩
    have E : a+t=b := by dsimp [t]; ring
    refine ⟨⟨e (a+t,y),inner y t T⟩,(visible y t Tr).mpr (by rw [E]; exact ⟨B,C⟩),?_⟩
    symm
    exact Quotient.sound (show R.r (j y) ⟨e (a+t,y),inner y t T⟩ from
      ⟨t,Ioo_subset_Icc_self Tr,move y t Tr⟩)

/-- In any actual open chart on the small quotient, the relative
closed selected base is exactly the closure of the actual open
positive-gap fibres from the larger original vertical room. -/
theorem actualS1_closed_intrinsic_selected_base_retains_the_same_larger_native_window
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (U : Set X) (φ : ℝ×X→X) (r : ℝ)
    (A : ActualS1ShortLocalFlowData U φ r) (D : Set X)
    (e : ℝ×Y→X) (a d : ℝ) (dr : d≤r) (lo hi : Y→ℝ)
    (loT : ∀ y,lo y∈Ioo (a-d) (a+d)) (hiT : ∀ y,hi y∈Ioo (a-d) (a+d))
    (center : ∀ y,e (a,y)∈U)
    (inner : ∀ y t,t∈Ioo (-d) d→e (a+t,y)∈U)
    (move : ∀ y t,t∈Ioo (-r) r→φ (t,e (a,y))=e (a+t,y))
    (visible : ∀ y t,t∈Ioo (-r) r→(e (a+t,y)∈D↔lo y<a+t∧a+t<hi y)) :
    let R := actualS1ShortLocalFlowSetoid U φ r A
    let p : U→Quotient R := Quotient.mk R
    let β : Y→Quotient R := fun y=>p ⟨e (a,y),center y⟩
    Topology.IsOpenEmbedding β→∀ y,β y∈closure (p '' (Subtype.val ⁻¹' D))↔y∈closure {w | lo w<hi w} := by
  intro R p β B y
  have E : β ⁻¹' (p '' (Subtype.val ⁻¹' D))={w | lo w<hi w} := by
    ext w
    exact actualS1_actual_visible_short_quotient_class_reads_its_true_larger_window_and_inner_visibility
      U φ r A D e a d dr lo hi loT hiT center inner move visible w
  rw [←E]
  exact actualS1_open_true_transverse_chart_reads_the_actual_relative_visible_closure β B _ y

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_actual_visible_short_quotient_class_reads_its_true_larger_window_and_inner_visibility
#print axioms EMClassification.Tod4.actualS1_closed_intrinsic_selected_base_retains_the_same_larger_native_window
