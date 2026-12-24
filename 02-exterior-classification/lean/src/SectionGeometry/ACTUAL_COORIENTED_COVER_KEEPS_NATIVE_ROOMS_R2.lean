import TOD4_S1_ACTUAL_COORIENTED_NATIVE_ROOM_TRANSITION_R2

open Set Filter Function
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Keep the real native chart and clock attached to the monodromy cover.
Then its positive/negative jump can be read back on actual future arcs. -/
theorem actualS1_actual_canonical_cover_reads_native_rooms
    {X : Type*} [TopologicalSpace X] (S : Set X) (Sc : IsClosed S)
    (U : S→Set X) (Uo : ∀ x,IsOpen (U x)) (Ux : ∀ x,x.val∈U x)
    (d : S→X→ℝ) (Dc : ∀ x,ContinuousOn (d x) (U x))
    (Z : ∀ i x,x∈U i→(x∈S↔d i x=0))
    (side : ∀ i j x,x∈U i∩U j→x∈S→
      ∀ᶠ y in 𝓝 x,(0<d i y↔0<d j y)) :
    ∃ K : ActualS1OriginalCoorientedCutCharts X S,
      ∀ i : S,K.U i.val=U i ∧ K.d i.val=d i := by
  classical
  let V (x : X) := if h : x∈S then U ⟨x,h⟩ else Sᶜ
  let f (x : X) : X→ℝ := if h : x∈S then d ⟨x,h⟩ else fun _=>1
  refine ⟨⟨V,?_,?_,f,?_,?_,?_⟩,?_⟩
  · intro x
    by_cases X : x∈S
    · simp only [V,dite_eq_left X]
      exact Uo ⟨x,X⟩
    · simp only [V,dite_eq_right X]
      exact Sc.isOpen_compl
  · intro x
    by_cases X : x∈S
    · simp only [V,dite_eq_left X]
      exact Ux ⟨x,X⟩
    · simp only [V,dite_eq_right X]
      exact X
  · intro x
    by_cases X : x∈S
    · simp only [V,f,dite_eq_left X]
      exact Dc ⟨x,X⟩
    · simp only [V,f,dite_eq_right X]
      exact continuousOn_const
  · intro i x D
    by_cases I : i∈S
    · simp only [f,dite_eq_left I]
      apply Z ⟨i,I⟩ x
      simpa only [V,dite_eq_left I] using D
    · have N : x∉S := by simpa only [V,dite_eq_right I,mem_compl_iff] using D
      simp [f,I,N]
  · intro i j x R X
    have I : i∈S := by
      by_contra N
      exact (show x∉S by simpa only [V,dite_eq_right N,mem_compl_iff] using R.1) X
    have J : j∈S := by
      by_contra N
      exact (show x∉S by simpa only [V,dite_eq_right N,mem_compl_iff] using R.2) X
    simpa only [f,dite_eq_left I,dite_eq_left J] using
      side ⟨i,I⟩ ⟨j,J⟩ x (by simpa only [V,dite_eq_left I,dite_eq_left J] using R) X
  · intro i
    simp only [V,f,dite_eq_left i.property,Subtype.eta,and_self]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_actual_canonical_cover_reads_native_rooms