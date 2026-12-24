import TOD4_STATIONARY_END_TIME_ACTUAL_GLUING_R2
import Mathlib.Topology.Compactness.Compact

open Set Function TopologicalSpace
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

variable {Q ι : Type*} [TopologicalSpace Q] [Finite ι]

/-- Finite original stationary-radial collars already identified
in the true orbit space. The compact-complement requirement is
only at the initial choice; every longer transition complement
is then deduced from the actual compact closed radius slabs.
The high tails are closed in the original noncompact orbit
space when defined with non-strict log radius. -/
structure ActualGraphNativeLogClockCollars (Q ι : Type*) [TopologicalSpace Q] where
  room : ι→Opens Q
  depth : ι→Q→ℝ
  start : ι→ℝ
  continuousDepth : ∀ i,ContinuousOn (depth i) (room i)
  separate : ∀ i j,i≠j→Disjoint (room i : Set Q) (room j)
  closedHigh : ∀ i b,start i≤b→IsClosed ((room i : Set Q)∩(depth i) ⁻¹' Ici b)
  compactSlab : ∀ i b,start i≤b→IsCompact ((room i : Set Q)∩(depth i) ⁻¹' Icc (start i) b)
  initialComplement : IsCompact (⋃ i,(room i : Set Q)∩(depth i) ⁻¹' Ioi (start i))ᶜ

def ActualGraphNativeLogClockCollars.above (C : ActualGraphNativeLogClockCollars Q ι)
    (i : ι) (b : ℝ) : Opens Q :=
  ⟨(C.room i : Set Q)∩(C.depth i) ⁻¹' Ioi b,
    (C.continuousDepth i).isOpen_inter_preimage (C.room i).isOpen isOpen_Ioi⟩

def ActualGraphNativeLogClockCollars.between (C : ActualGraphNativeLogClockCollars Q ι)
    (i : ι) (b : ℝ) : Opens Q :=
  ⟨(C.room i : Set Q)∩(C.depth i) ⁻¹' Ioo (C.start i) b,
    (C.continuousDepth i).isOpen_inter_preimage (C.room i).isOpen isOpen_Ioo⟩

def ActualGraphNativeLogClockCollars.initialClosedSlab (C : ActualGraphNativeLogClockCollars Q ι)
    (i : ι) : Set Q :=
  (C.room i : Set Q)∩(C.depth i) ⁻¹' Icc (C.start i) (C.start i+1)

theorem ActualGraphNativeLogClockCollars.initialClosedSlab_compact
    (C : ActualGraphNativeLogClockCollars Q ι) (i : ι) :
    IsCompact (C.initialClosedSlab i) :=
  C.compactSlab i _ (le_add_of_nonneg_right zero_le_one)

set_option maxHeartbeats 11000000 in
/-- A longer gluing interval adds only compact genuine native
annuli. It never changes the compact bound obtained on the
initial annulus, and it never forces the original angular
labels or the phases at two different ends to agree. -/
theorem ActualGraphNativeLogClockCollars.own_finite_marked_end_windows
    (C : ActualGraphNativeLogClockCollars Q ι) (finish : ι→ℝ)
    (f : ∀ i,C.start i+1≤finish i) :
    ∃ (I : Opens Q) (W : Set Q),IsCompact W∧
      (I : Set Q)⊆W ∧ (∀ i,(C.between i (finish i+2) : Set Q)⊆W)∧
      (∀ q,q∈I∨∃ i,q∈C.between i (finish i+2)∨q∈C.above i (finish i+1)) ∧
      (∀ i,Disjoint (I : Set Q) (C.above i (finish i+1)))∧
      (∀ i j,i≠j→Disjoint
        ((C.between i (finish i+2) : Set Q)∪C.above i (finish i+1))
        ((C.between j (finish j+2) : Set Q)∪C.above j (finish j+1))) ∧
      (∀ i q,q∈(I : Set Q)→q∈C.between i (finish i+2)→q∈C.initialClosedSlab i) ∧
      ∀ i q,q∈C.above i (finish i+1)→finish i<C.depth i q := by
  let high (i : ι) := (C.room i : Set Q)∩(C.depth i) ⁻¹' Ici (C.start i+1)
  have highC (i : ι) : IsClosed (high i) :=
    C.closedHigh i _ (le_add_of_nonneg_right zero_le_one)
  let I : Opens Q := ⟨(⋃ i,high i)ᶜ,(isClosed_iUnion_of_finite highC).isOpen_compl⟩
  let W : Set Q := (⋃ i,(C.above i (finish i+2) : Set Q))ᶜ
  let slab (i : ι) := (C.room i : Set Q)∩(C.depth i) ⁻¹' Icc (C.start i) (finish i+2)
  have f' (i : ι) : C.start i≤finish i+2 := by linarith only [f i]
  have slabC : IsCompact (⋃ i,slab i) := isCompact_iUnion (fun i=>C.compactSlab i _ (f' i))
  have WC : IsClosed W :=
    (isOpen_iUnion (fun i=>(C.above i (finish i+2)).isOpen)).isClosed_compl
  have WI : W⊆(⋃ i,(C.above i (C.start i) : Set Q))ᶜ ∪ ⋃ i,slab i := by
    intro x X
    by_cases D : x∈⋃ i,(C.above i (C.start i) : Set Q)
    · obtain ⟨i,J⟩ := mem_iUnion.mp D
      have W' : ¬ finish i+2<C.depth i x := fun N=>X (mem_iUnion.mpr ⟨i,J.1,N⟩)
      exact Or.inr (mem_iUnion.mpr ⟨i,J.1,J.2.le,le_of_not_gt W'⟩)
    · exact Or.inl D
  have Wcompact := (C.initialComplement.union slabC).of_isClosed_subset WC WI
  have highRoom (i : ι) {x : Q} (X : x∈C.above i (finish i+1)) : x∈high i := by
    refine ⟨X.1,?_⟩
    have D : finish i+1<C.depth i x := X.2
    change C.start i+1≤C.depth i x
    linarith only [D,f i]
  refine ⟨I,W,Wcompact,?_,?_,?_,?_,?_,?_,?_⟩
  · intro q Qh
    change q∉⋃ i,(C.above i (finish i+2) : Set Q)
    intro H
    obtain ⟨i,A⟩ := mem_iUnion.mp H
    have B : q∈C.above i (finish i+1) :=
      ⟨A.1,(show finish i+1<finish i+2 by linarith).trans A.2⟩
    exact Qh (mem_iUnion.mpr ⟨i,highRoom i B⟩)
  · intro i q Qh
    change q∉⋃ j,(C.above j (finish j+2) : Set Q)
    intro H
    obtain ⟨j,J⟩ := mem_iUnion.mp H
    by_cases ij : i=j
    · subst j
      exact (not_lt_of_ge J.2.le) Qh.2.2
    · exact Set.disjoint_left.mp (C.separate i j ij) Qh.1 J.1
  · intro q
    by_cases A : q∈⋃ i,high i
    · obtain ⟨i,Ih⟩ := mem_iUnion.mp A
      right
      refine ⟨i,?_⟩
      by_cases D : finish i+1<C.depth i q
      · exact Or.inr ⟨Ih.1,D⟩
      · have H : C.start i+1≤C.depth i q := Ih.2
        left
        refine ⟨Ih.1,?_,?_⟩
        · linarith only [H]
        · have L := le_of_not_gt D
          linarith only [L]
    · exact Or.inl A
  · intro i
    exact Set.disjoint_left.mpr (fun q g h=>g (mem_iUnion.mpr ⟨i,highRoom i h⟩))
  · intro i j ij
    apply Set.disjoint_left.mpr
    intro q a b
    have Ai : q∈(C.room i : Set Q) := a.elim And.left And.left
    have Bj : q∈(C.room j : Set Q) := b.elim And.left And.left
    exact Set.disjoint_left.mp (C.separate i j ij) Ai Bj
  · intro i q g h
    have U : ¬ C.start i+1≤C.depth i q := fun E=>g (mem_iUnion.mpr ⟨i,h.1,E⟩)
    exact ⟨h.1,h.2.1.le,(lt_of_not_ge U).le⟩
  · intro i q Qh
    exact (lt_add_of_pos_right (finish i) zero_lt_one).trans Qh.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.ActualGraphNativeLogClockCollars.initialClosedSlab_compact
#print axioms EMClassification.Tod4.ActualGraphNativeLogClockCollars.own_finite_marked_end_windows
