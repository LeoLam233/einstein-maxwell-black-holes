import TOD4_GRAPH_ACTUAL_HOLDER_BANACH_PAIR_R3

/-! Physical pointwise products stay in the same Hölder
Banach carrier. The off-diagonal coordinate is the actual
Leibniz difference, even before taking any limiting slope. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology BoundedContinuousFunction
noncomputable section
variable {X : Type*} [MetricSpace X]

def actualGraphHolderPairFirst : C(ActualGraphHolderPairs X,X) :=
  ⟨fun q=>q.val.1,continuous_fst.comp continuous_subtype_val⟩

def actualGraphHolderPairSecond : C(ActualGraphHolderPairs X,X) :=
  ⟨fun q=>q.val.2,continuous_snd.comp continuous_subtype_val⟩

def actualGraphHolderPairMul (α : ℝ)
    (p q : actualGraphHolderSubmodule X α) : actualGraphHolderSubmodule X α := by
  let X₁ := p.val.1.compContinuous actualGraphHolderPairFirst
  let X₂ := q.val.1.compContinuous actualGraphHolderPairSecond
  refine ⟨(p.val.1*q.val.1,X₁*q.val.2+p.val.2*X₂),?_⟩
  intro a
  have I : p.val.2 a*dist a.val.1 a.val.2^α=p.val.1 a.val.1-p.val.1 a.val.2 := p.property a
  have J : q.val.2 a*dist a.val.1 a.val.2^α=q.val.1 a.val.1-q.val.1 a.val.2 := q.property a
  change (p.val.1 a.val.1*q.val.2 a+p.val.2 a*q.val.1 a.val.2)*dist a.val.1 a.val.2^α=
    p.val.1 a.val.1*q.val.1 a.val.1-p.val.1 a.val.2*q.val.1 a.val.2
  calc
    _ = p.val.1 a.val.1*(q.val.2 a*dist a.val.1 a.val.2^α)+
      q.val.1 a.val.2*(p.val.2 a*dist a.val.1 a.val.2^α) := by ring
    _ = _ := by rw [I,J]; ring

theorem actualGraphHolderPairMul_reads_same_value (α : ℝ)
    (p q : actualGraphHolderSubmodule X α) (x : X) :
    (actualGraphHolderPairMul α p q).val.1 x=p.val.1 x*q.val.1 x := rfl

theorem actualGraphHolderPairMul_reads_same_quotient (α : ℝ)
    (p q : actualGraphHolderSubmodule X α) (x : ActualGraphHolderPairs X) :
    (actualGraphHolderPairMul α p q).val.2 x=p.val.1 x.val.1*q.val.2 x+
       p.val.2 x*q.val.1 x.val.2 := rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphHolderPairMul_reads_same_value
#print axioms EMClassification.Tod4.actualGraphHolderPairMul_reads_same_quotient
