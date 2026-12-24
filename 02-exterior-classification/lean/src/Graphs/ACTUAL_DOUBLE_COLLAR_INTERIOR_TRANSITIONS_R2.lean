import TOD4_GRAPH_ACTUAL_DOUBLE_INTERIOR_CHART_R2
import TOD4_GRAPH_ACTUAL_DOUBLE_PRODUCT_OVERLAP_R2

/-! Signed collar and unchanged interior charts on the actual
double meet strictly away from the join. Their transitions are
the original one-sided coordinate changes, with the sign of the
radial coordinate changed only on the negative sheet. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology ContDiff
noncomputable section
variable {B E : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualFillingSideSign (s : Bool) (q : ℝ×E) : ℝ×E :=
  (if s then q.1 else -q.1,q.2)

theorem actualFillingSideSign_smooth (s : Bool) :
    ContDiff ℝ ∞ (actualFillingSideSign s : ℝ×E→ℝ×E) := by
  cases s
  · exact contDiff_fst.neg.prodMk contDiff_snd
  · exact contDiff_fst.prodMk contDiff_snd

omit [NormedSpace ℝ E] in
theorem actualFillingDouble_core_to_collar_same_signed_original_coordinates
    (d : B→ℝ) (D : Continuous d) (d₀ : ∀ x,0≤d x) (s : Bool)
    (f : OpenPartialHomeomorph B (ℝ×E)) (P : ∀ x∈f.source,0<d x)
    (e : OpenPartialHomeomorph B (Set.Ici (0:ℝ)×E))
    (R : ∀ x∈e.source,(e x).1.val=d x) :
    let U := actualFillingDouble_interior_chart d D d₀ s f P
    let V := actualFillingDouble_signed_collar d d₀ e R
    EqOn (V∘U.symm) (fun y=>actualFillingSideSign s ((e (f.symm y)).1.val,(e (f.symm y)).2))
      {y | y∈U.target ∧ U.symm y∈V.source} := by
  intro U V y Y
  have h : f.symm y∈e.source := Y.2
  change ((if s then d (f.symm y) else -d (f.symm y)),(e (f.symm y)).2)=_
  rw [←R _ h]
  rfl

def actualFillingNonnegativeRadialRepack (q : ℝ×E) : Set.Ici (0:ℝ)×E :=
  (⟨max 0 q.1,Set.mem_Ici.mpr (le_max_left _ _)⟩,q.2)

omit [NormedSpace ℝ E] in
theorem actualFillingDouble_collar_to_core_same_unsigned_original_coordinates
    (d : B→ℝ) (D : Continuous d) (d₀ : ∀ x,0≤d x) (s : Bool)
    (f : OpenPartialHomeomorph B (ℝ×E)) (P : ∀ x∈f.source,0<d x)
    (e : OpenPartialHomeomorph B (Set.Ici (0:ℝ)×E))
    (R : ∀ x∈e.source,(e x).1.val=d x) :
    let U := actualFillingDouble_interior_chart d D d₀ s f P
    let V := actualFillingDouble_signed_collar d d₀ e R
    EqOn (U∘V.symm) (f∘e.symm∘actualFillingNonnegativeRadialRepack∘actualFillingSideSign s)
      {y | y∈V.target ∧ V.symm y∈U.source} := by
  intro U V y Y
  have H : (V.symm y).val.1=y.1 :=
    congrArg Prod.fst (V.right_inv Y.1)
  have side : actualFillingDoubleOpenSide d s (V.symm y) := Y.2.2
  have E : actualFillingAbsCollarCoord y=
      actualFillingNonnegativeRadialRepack (actualFillingSideSign s y) := by
    apply Prod.ext
    · apply Subtype.ext
      cases s
      · change (V.symm y).val.1<0 at side
        rw [H] at side
        change |y.1|=max 0 (-y.1)
        rw [abs_of_neg side,max_eq_right (neg_nonneg.mpr side.le)]
      · change 0<(V.symm y).val.1 at side
        rw [H] at side
        change |y.1|=max 0 y.1
        rw [abs_of_pos side,max_eq_right side.le]
    · rfl
  change f (e.symm (actualFillingAbsCollarCoord y))=
    f (e.symm (actualFillingNonnegativeRadialRepack (actualFillingSideSign s y)))
  rw [E]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFillingSideSign_smooth
#print axioms EMClassification.Tod4.actualFillingDouble_core_to_collar_same_signed_original_coordinates
#print axioms EMClassification.Tod4.actualFillingDouble_collar_to_core_same_unsigned_original_coordinates
