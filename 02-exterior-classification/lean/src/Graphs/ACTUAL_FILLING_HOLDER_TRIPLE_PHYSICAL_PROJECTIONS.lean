import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_CLOSED_LOCAL_JET_R9

namespace EMClassification.Tod4
open scoped Topology
noncomputable section
def actualFillingHolderTripleOf {H : Type*} (q : Ix3→H) : ActualFillingHolderTriple H :=
  (q 0,q 1,q 2)

theorem actualFillingHolderTripleOf_projection {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (q : Ix3→H) (i : Ix3) :
    actualFillingHolderTripleProjection i (actualFillingHolderTripleOf q)=q i := by
  fin_cases i <;> simp [actualFillingHolderTripleProjection,actualFillingHolderTripleOf]


end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFillingHolderTripleOf_projection
