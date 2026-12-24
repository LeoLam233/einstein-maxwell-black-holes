import TOD4_GRAPH_ACTUAL_DOUBLE_COLLAR_INTERIOR_TRANSITIONS_R2
import TOD4_GRAPH_ACTUAL_DOUBLE_CLOSED_SMOOTH_ATLAS

/-! §7.2 on the actual identity double. The chart at a join keeps
the physical angular label; only the original defining radius acquires
a sign. In particular distinct terminal labels are not identified
and no extension across an unsigned absolute value is differentiated. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology ContDiff Manifold
noncomputable section

variable {B E I J : Type*} [TopologicalSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact data on the truncated original copy, before doubling. The two
mixed transition laws are only on the genuine positive radial overlaps. -/
structure ActualFillingOriginalInteriorAndTerminalCharts (d : B→ℝ) (I J E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  dcont : Continuous d
  dnonneg : ∀ x,0≤d x
  core : I→OpenPartialHomeomorph B (ℝ×E)
  terminal : J→OpenPartialHomeomorph B (Ici (0:ℝ)×E)
  core_pos : ∀ i x,x∈(core i).source→0<d x
  terminal_read : ∀ j x,x∈(terminal j).source→(terminal j x).1.val=d x
  cover_pos : ∀ x,0<d x→∃ i,x∈(core i).source
  cover_zero : ∀ x,d x=0→∃ j,x∈(terminal j).source
  core_change : ∀ i k,ContDiffOn ℝ ∞ ((core k)∘(core i).symm)
    {y | y∈(core i).target ∧ (core i).symm y∈(core k).source}
  native_to_terminal : ∀ i j,ContDiffOn ℝ ∞
    (fun y=>((terminal j ((core i).symm y)).1.val,(terminal j ((core i).symm y)).2))
    {y | y∈(core i).target ∧ (core i).symm y∈(terminal j).source}
  terminal_to_native : ∀ j i,ContDiffOn ℝ ∞
    ((core i)∘(terminal j).symm∘actualFillingNonnegativeRadialRepack)
    {y | 0<y.1 ∧ actualFillingNonnegativeRadialRepack y∈(terminal j).target ∧
      (terminal j).symm (actualFillingNonnegativeRadialRepack y)∈(core i).source}
  terminal_angle : ∀ j k,∃ (φ : E→E) (U : Set E),ContDiffOn ℝ ∞ φ U ∧
    ∀ x∈(terminal j).source∩(terminal k).source,
      (terminal j x).2∈U∧(terminal k x).2=φ (terminal j x).2

abbrev ActualFillingWrittenDoubleIndex (I J : Type*) := (Bool×I)⊕J

def ActualFillingOriginalInteriorAndTerminalCharts.writtenDoubleChart {d : B→ℝ}
    (A : ActualFillingOriginalInteriorAndTerminalCharts d I J E) :
    ActualFillingWrittenDoubleIndex I J→OpenPartialHomeomorph (ActualFillingDouble d) (ℝ×E)
  | .inl (s,i) => actualFillingDouble_interior_chart d A.dcont A.dnonneg s (A.core i) (A.core_pos i)
  | .inr j => actualFillingDouble_signed_collar d A.dnonneg (A.terminal j) (A.terminal_read j)

set_option maxHeartbeats 10000000 in
theorem ActualFillingOriginalInteriorAndTerminalCharts.writtenDoubleTransitionSmooth {d : B→ℝ}
    (A : ActualFillingOriginalInteriorAndTerminalCharts d I J E) :
    ∀ i k,ContDiffOn ℝ ∞ ((A.writtenDoubleChart i).symm.trans (A.writtenDoubleChart k))
       ((A.writtenDoubleChart i).symm.trans (A.writtenDoubleChart k)).source := by
  rintro (⟨s,i⟩|j) (⟨t,k⟩|k)
  · let U := A.writtenDoubleChart (.inl (s,i))
    let V := A.writtenDoubleChart (.inl (t,k))
    let O := {y|y∈U.target∧U.symm y∈V.source}
    change ContDiffOn ℝ ∞ (V∘U.symm) O
    have maps (y : ℝ×E) (Y : y∈O) :
        y∈(A.core i).target ∧ (A.core i).symm y∈(A.core k).source := by
      exact ⟨Y.1,Y.2.1⟩
    refine ((A.core_change i k).mono maps).congr ?_
    intro y Y
    rfl
  · let U := A.writtenDoubleChart (.inl (s,i))
    let V := A.writtenDoubleChart (.inr k)
    let O := {y|y∈U.target∧U.symm y∈V.source}
    change ContDiffOn ℝ ∞ (V∘U.symm) O
    have maps (y : ℝ×E) (Y : y∈O) :
        y∈(A.core i).target ∧ (A.core i).symm y∈(A.terminal k).source :=
      ⟨Y.1,Y.2⟩
    refine ((actualFillingSideSign_smooth (E:=E) s).contDiffOn.comp
      ((A.native_to_terminal i k).mono maps) (mapsTo_univ _ _)).congr ?_
    exact actualFillingDouble_core_to_collar_same_signed_original_coordinates
      d A.dcont A.dnonneg s (A.core i) (A.core_pos i) (A.terminal k) (A.terminal_read k)
  · let U := A.writtenDoubleChart (.inr j)
    let V := A.writtenDoubleChart (.inl (t,k))
    let O := {y|y∈U.target∧U.symm y∈V.source}
    change ContDiffOn ℝ ∞ (V∘U.symm) O
    have maps (y : ℝ×E) (Y : y∈O) :
        let z := actualFillingSideSign t y
        0<z.1∧actualFillingNonnegativeRadialRepack z∈(A.terminal j).target∧
          (A.terminal j).symm (actualFillingNonnegativeRadialRepack z)∈(A.core k).source := by
      have T : actualFillingAbsCollarCoord y∈(A.terminal j).target := Y.1
      have C : (A.terminal j).symm (actualFillingAbsCollarCoord y)∈(A.core k).source := Y.2.1
      have f : (U.symm y).val.1=y.1 := congrArg Prod.fst (U.right_inv Y.1)
      have side : actualFillingDoubleOpenSide d t (U.symm y) := Y.2.2
      have q : 0<(actualFillingSideSign t y).1 := by
        cases t
        · change (U.symm y).val.1<0 at side
          change 0< -y.1
          rwa [←f,neg_pos]
        · change 0<(U.symm y).val.1 at side
          change 0<y.1
          rwa [←f]
      have E : actualFillingAbsCollarCoord y=
          actualFillingNonnegativeRadialRepack (actualFillingSideSign t y) := by
        apply Prod.ext
        · apply Subtype.ext
          cases t
          · change 0< -y.1 at q
            change |y.1|=max 0 (-y.1)
            rw [abs_of_neg (neg_pos.mp q),max_eq_right q.le]
          · change 0<y.1 at q
            change |y.1|=max 0 y.1
            rw [abs_of_pos q,max_eq_right q.le]
        · rfl
      exact ⟨q,E ▸ T,by rw [←E]; exact C⟩
    refine ((A.terminal_to_native j k).comp
      (actualFillingSideSign_smooth (E:=E) t).contDiffOn maps).congr ?_
    exact actualFillingDouble_collar_to_core_same_unsigned_original_coordinates
      d A.dcont A.dnonneg t (A.core k) (A.core_pos k) (A.terminal j) (A.terminal_read j)
  · obtain ⟨φ,Q,QD,h⟩ := A.terminal_angle j k
    exact actualFillingDouble_same_product_overlap_smooth d A.dnonneg
      (A.terminal j) (A.terminal k) (A.terminal_read j) (A.terminal_read k) φ Q QD
      (fun y Y=>(h y Y).2) (fun y Y=>(h y Y).1)

/-- The assembled atlas uses the literal two interior copies and the
literal signed normal coordinate, retaining all separate end labels. -/
def ActualFillingOriginalInteriorAndTerminalCharts.closedWrittenDoubleCover {d : B→ℝ}
    (A : ActualFillingOriginalInteriorAndTerminalCharts d I J E) :
    ActualPhysicalDoubleChartCover d (ActualFillingWrittenDoubleIndex I J) (ℝ×E) where
  chart := A.writtenDoubleChart
  cover z := by
    obtain ⟨⟨s,x⟩,ex⟩ := z.property
    have h : actualFillingDoubleIncl d s x=z := Subtype.ext ex
    rw [←h]
    by_cases P : 0<d x
    · obtain ⟨i,hi⟩ := A.cover_pos x P
      exact ⟨.inl (s,i),(actualFillingDouble_interior_same_sheet d A.dcont A.dnonneg s
          (A.core i) (A.core_pos i) x hi).1⟩
    · obtain ⟨j,hj⟩ := A.cover_zero x (le_antisymm (le_of_not_gt P) (A.dnonneg x))
      exact ⟨.inr j,hj⟩
  transition := A.writtenDoubleTransitionSmooth

theorem ActualFillingOriginalInteriorAndTerminalCharts.originalDoubleClosedConnectedSmooth
    {d : B→ℝ} [CompactSpace B] [ConnectedSpace B] [T2Space B] [SecondCountableTopology B]
    (A : ActualFillingOriginalInteriorAndTerminalCharts d I J E) (join : ∃ x,d x=0) :
    let _ : ChartedSpace (ℝ×E) (ActualFillingDouble d) :=
      A.closedWrittenDoubleCover.sameChartedSpace d
    CompactSpace (ActualFillingDouble d) ∧ ConnectedSpace (ActualFillingDouble d) ∧
      T2Space (ActualFillingDouble d) ∧ SecondCountableTopology (ActualFillingDouble d) ∧
      IsManifold (modelWithCornersSelf ℝ (ℝ×E)) ∞ (ActualFillingDouble d) :=
  A.closedWrittenDoubleCover.sameDoubleClosedConnectedSmooth d A.dcont join

theorem ActualFillingOriginalInteriorAndTerminalCharts.originalChartReadsSameCopyAndExactJoin
    {d : B→ℝ} (A : ActualFillingOriginalInteriorAndTerminalCharts d I J E) :
    (∀ s i x,x∈(A.core i).source→
      actualFillingDoubleIncl d s x∈(A.writtenDoubleChart (.inl (s,i))).source ∧
      A.writtenDoubleChart (.inl (s,i)) (actualFillingDoubleIncl d s x)=A.core i x) ∧
    (∀ j x,(A.writtenDoubleChart (.inr j)) (actualFillingDoubleReflect d x)=
      (-(A.writtenDoubleChart (.inr j) x).1,(A.writtenDoubleChart (.inr j) x).2)) :=
  ⟨fun s i x X=>actualFillingDouble_interior_same_sheet d A.dcont A.dnonneg s
      (A.core i) (A.core_pos i) x X,
    fun j x=>actualFillingDouble_signed_collar_reflection d A.dnonneg
      (A.terminal j) (A.terminal_read j) x⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualFillingOriginalInteriorAndTerminalCharts.writtenDoubleTransitionSmooth
#print axioms EMClassification.Tod4.ActualFillingOriginalInteriorAndTerminalCharts.originalDoubleClosedConnectedSmooth
#print axioms EMClassification.Tod4.ActualFillingOriginalInteriorAndTerminalCharts.originalChartReadsSameCopyAndExactJoin
