import TOD4_TOD5_S1_ACTUAL_TWO_STRUCTURED_LOCAL_WEAK_ROOMS_GLUE_IN_THE_REAL_OPEN_BASE_SPAN_AT_THE_SAME_ORIGINAL_ANCHOR_R2

namespace EMClassification.Tod4
open Set Function Topology
open scoped Topology
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Restriction to the open transverse span preserves all the
genuine contacts and the same quotient representatives. No values
of the quotient map outside its real short source are invented. -/
def ActualS1ShortClosedWeakRoom.restrictToOpenSpan
    {U : Set X} {φ : ℝ×X→X} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r}
    {τ : X→ℝ} {e : Y→Quotient (actualS1ShortLocalFlowSetoid U φ r A)}
    {D : Set Y} {P F E : Set X} (G : ActualS1ShortClosedWeakRoom U φ r A τ e D P F E)
    (W : Set Y) (Wo : IsOpen W) :
    ActualS1ShortClosedWeakRoom U φ r A τ (e∘(Subtype.val : W→Y))
      (Subtype.val ⁻¹' D) P F E := by
  let j : W→Y := Subtype.val
  have read (y : W) : y∈closure (j ⁻¹' D)↔y.val∈closure D :=
    (actualS1_open_true_transverse_chart_reads_the_actual_relative_visible_closure
      j Wo.isOpenEmbedding_subtypeVal D y).symm
  have cf : MapsTo j (closure (j ⁻¹' D)∩j ⁻¹' G.O) (closure D∩G.O) :=
    fun y Z=>⟨(read y).mp Z.1,Z.2⟩
  exact ⟨j ⁻¹' G.O,G.Oo.preimage continuous_subtype_val,G.J,G.Jo,G.a,
    (fun t=>G.f t∘j),G.lo∘j,G.hi∘j,G.h∘j,
    G.hC.comp continuous_subtype_val.continuousOn cf,
    G.γ∘j,G.γC.comp continuous_subtype_val.continuousOn cf,
    (fun y Y=>G.repr y.val Y),(fun y Y t T=>G.motion y.val Y t T),
    (fun y Y=>G.positive y.val Y),(fun y Y=>G.contact y.val (cf Y))⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.ActualS1ShortClosedWeakRoom.restrictToOpenSpan
