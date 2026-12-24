import TOD4_STATIONARY_END_TIME_SOFT_MATCH
import MODEL_FOUNDATION_R3

/-! Assemble the actual compact-core time and every end time on
one stationary product. The choice of a chart is a choice on
the original orbit base; exact overlaps make it invisible to
all values and derivatives. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology Manifold ContDiff
noncomputable section

inductive ActualStationaryEndTimePatch (ι : Type*) where
  | core : ActualStationaryEndTimePatch ι
  | band (i : ι) : ActualStationaryEndTimePatch ι
  | endTime (i : ι) : ActualStationaryEndTimePatch ι

variable {B ι : Type*} [TopologicalSpace B]

structure ActualStationaryEndTimeCover (B ι : Type*) [TopologicalSpace B] where
  interior : Opens B
  band : ι→Opens B
  tail : ι→Opens B
  cover : ∀ y,y∈interior∨∃ i,y∈band i∨y∈tail i
  endSeparate : ∀ i j,i≠j→Disjoint ((band i : Set B)∪tail i) ((band j : Set B)∪tail j)
  tailAway : ∀ i,Disjoint (interior : Set B) (tail i)
  corePhase : ℝ×B→ℝ
  endPhase : ι→ℝ×B→ℝ
  a : ι→B→ℝ
  b : ι→B→ℝ
  bound : ι→ℝ
  coreBand : ∀ i (p : ℝ×B),p.2∈interior→p.2∈band i→
    |corePhase p-endPhase i p|≤bound i ∧ a i p.2= -bound i-2 ∧ b i p.2=bound i+2
  bandTail : ∀ i y,y∈band i→y∈tail i→a i y=0 ∧ b i y= -2

def ActualStationaryEndTimeCover.domain (C : ActualStationaryEndTimeCover B ι) :
    ActualStationaryEndTimePatch ι→Opens B
  | .core => C.interior
  | .band i => C.band i
  | .endTime i => C.tail i

def ActualStationaryEndTimeCover.phase (C : ActualStationaryEndTimeCover B ι)
    (m : ActualStationarySmoothAbs) :
    ActualStationaryEndTimePatch ι→ℝ×B→ℝ
  | .core => C.corePhase
  | .band i => fun p=>m.matchTime (C.endPhase i p) (C.corePhase p) (C.a i p.2) (C.b i p.2)
  | .endTime i => C.endPhase i

theorem ActualStationaryEndTimeCover.coverAt (C : ActualStationaryEndTimeCover B ι) (y : B) :
    ∃ k,y∈C.domain k := by
  rcases C.cover y with H | ⟨i,H|H⟩
  · exact ⟨.core,H⟩
  · exact ⟨.band i,H⟩
  · exact ⟨.endTime i,H⟩

theorem ActualStationaryEndTimeCover.phase_overlap
    (C : ActualStationaryEndTimeCover B ι) (m : ActualStationarySmoothAbs)
    (k l : ActualStationaryEndTimePatch ι) (p : ℝ×B)
    (K : p.2∈C.domain k) (L : p.2∈C.domain l) :
    C.phase m k p=C.phase m l p := by
  have init (i : ι) (h : p.2∈C.interior) (b : p.2∈C.band i) :
      C.phase m (.band i) p=C.corePhase p := by
    obtain ⟨F,a,B⟩ := C.coreBand i p h b
    change m.matchTime (C.endPhase i p) (C.corePhase p) (C.a i p.2) (C.b i p.2)=_
    rw [a,B]
    exact m.matchTime_exact_core (C.endPhase i p) (C.corePhase p) (C.bound i) F
  have tail (i : ι) (b : p.2∈C.band i) (h : p.2∈C.tail i) :
      C.phase m (.band i) p=C.endPhase i p := by
    obtain ⟨a,B⟩ := C.bandTail i p.2 b h
    change m.matchTime (C.endPhase i p) (C.corePhase p) (C.a i p.2) (C.b i p.2)=_
    rw [a,B]
    exact m.matchTime_exact_end (C.endPhase i p) (C.corePhase p)
  have same (i j : ι) (I : p.2∈(C.band i : Set B)∪C.tail i) (J : p.2∈(C.band j : Set B)∪C.tail j) :
      i=j := by
    by_contra H
    exact Set.disjoint_left.mp (C.endSeparate i j H) I J
  cases k with
  | core =>
    cases l with
    | core => rfl
    | band i => exact (init i K L).symm
    | endTime i => exact (Set.disjoint_left.mp (C.tailAway i) K L).elim
  | band i =>
    cases l with
    | core => exact init i L K
    | band j =>
      have E := same i j (Or.inl K) (Or.inl L)
      subst j
      rfl
    | endTime j =>
      have E := same i j (Or.inl K) (Or.inr L)
      subst j
      exact tail i K L
  | endTime i =>
    cases l with
    | core => exact (Set.disjoint_left.mp (C.tailAway i) L K).elim
    | band j =>
      have E := same i j (Or.inr K) (Or.inl L)
      subst j
      exact (tail i L K).symm
    | endTime j =>
      have E := same i j (Or.inr K) (Or.inr L)
      subst j
      rfl

def ActualStationaryEndTimeCover.gluedPhase (C : ActualStationaryEndTimeCover B ι)
    (m : ActualStationarySmoothAbs) (p : ℝ×B) : ℝ :=
  C.phase m (Classical.choose (C.coverAt p.2)) p

theorem ActualStationaryEndTimeCover.gluedPhase_same
    (C : ActualStationaryEndTimeCover B ι) (m : ActualStationarySmoothAbs)
    (k : ActualStationaryEndTimePatch ι) (p : ℝ×B) (K : p.2∈C.domain k) :
    C.gluedPhase m p=C.phase m k p :=
  C.phase_overlap m _ k p (Classical.choose_spec (C.coverAt p.2)) K

theorem ActualStationaryEndTimeCover.gluedPhase_same_original_affine_shift
    (C : ActualStationaryEndTimeCover B ι) (m : ActualStationarySmoothAbs)
    (U : ∀ s p,C.corePhase (s+p.1,p.2)=s+C.corePhase p)
    (T : ∀ i s p,C.endPhase i (s+p.1,p.2)=s+C.endPhase i p)
    (s : ℝ) (p : ℝ×B) :
    C.gluedPhase m (s+p.1,p.2)=s+C.gluedPhase m p := by
  obtain ⟨k,K⟩ := C.coverAt p.2
  rw [C.gluedPhase_same m k (s+p.1,p.2) K,C.gluedPhase_same m k p K]
  cases k with
  | core => exact U s p
  | endTime i => exact T i s p
  | band i =>
    change m.matchTime (C.endPhase i (s+p.1,p.2)) (C.corePhase (s+p.1,p.2)) (C.a i p.2) (C.b i p.2)=_
    rw [U,T]
    exact m.matchTime_same_stationary_translation s (C.endPhase i p) (C.corePhase p) (C.a i p.2) (C.b i p.2)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualStationaryEndTimeCover.phase_overlap
#print axioms EMClassification.Tod4.ActualStationaryEndTimeCover.gluedPhase_same
#print axioms EMClassification.Tod4.ActualStationaryEndTimeCover.gluedPhase_same_original_affine_shift
