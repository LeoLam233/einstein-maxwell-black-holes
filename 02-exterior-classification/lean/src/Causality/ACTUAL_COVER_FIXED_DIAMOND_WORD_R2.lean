import CAUSAL_ACTUAL_COVER_COMPRESSED_DIAMOND_WORD_R2
import CAUSAL_ACTUAL_ARRIVAL_FIXED_WORD_R2
import CAUSAL_ACTUAL_ARRIVAL_LABEL_JOINT_READ
import CAUSAL_ACTUAL_ARRIVAL_JOINT_TRANSIT_R3

open Set
namespace EMClassification

variable {M Y I : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace Y] [Finite I]

/-- On a subsequence, all the actual connectors use one exact finite
word and admit synchronized numbered lifted joints. Only their
projections are asserted to lie in the actual compact diamond. -/
theorem actualCoverProjectedReach_fixedDiamondWord
    (g : MetricField M) (V : (x : M) → TVec x) (D : Set M) (p : Y → D)
    (hp : Continuous p) (K : Set D)
    (U : I → Set D) (hU : ∀ i, IsOpen (U i)) (hcU : K ⊆ ⋃ i, U i)
    (a b : ℕ → Y) (h : ∀ n, ActualCoverProjectedReach g V D p (a n) (b n))
    (hdiamond : ∀ n r, CausalIn g V D (p (a n)) r → CausalIn g V D r (p (b n)) → r ∈ K) :
    ∃ (l : List I) (f : ℕ → ℕ) (u : ℕ → ℕ → Y),
      StrictMono f ∧ l.Nodup ∧
      (∀ n, u 0 n = a (f n) ∧ u l.length n = b (f n)) ∧
      (∀ n j, j ≤ l.length → p (u j n) ∈ K) ∧
      (∀ n j (hj : j < l.length), p (u j n) ∈ U (l[j]'hj) ∧
        p (u (j+1) n) ∈ U (l[j]'hj) ∧
        ActualCoverProjectedReach g V D p (u j n) (u (j+1) n)) := by
  classical
  choose w hW hchain using fun n => actualCoverProjectedReach_compressedWord_of_diamond
    g V D p hp K U hU hcU (h n) (hdiamond n)
  obtain ⟨l,f,hf,hnodup,he⟩ := actualArrival_fixedWord_of_nodup w hW
  have hsame (n : ℕ) :
      ActualLabelledReach (ActualCoverProjectedReach g V D p) (fun i => p ⁻¹' U i)
        (a (f n)) l (b (f n)) := he n ▸ hchain (f n)
  choose z hz0 hzL hz using fun n => (hsame n).jointRead
  refine ⟨l,f,(fun j n => z n j),hf,hnodup,fun n => ⟨hz0 n,hzL n⟩,?_,hz⟩
  intro n j hj
  obtain ⟨ha,hb⟩ := actualArrival_jointTransit
    (J := ActualCoverProjectedReach g V D p)
    (fun _ => Relation.ReflTransGen.refl) (by intro i j k h1 h2; exact h1.trans h2)
    (z n) l.length (fun i hi => (hz n i hi).2.2) j hj
  rw [hz0 n] at ha
  rw [hzL n] at hb
  exact hdiamond (f n) _ (actualCoverProjectedReach_forget g V D p ha)
    (actualCoverProjectedReach_forget g V D p hb)

end EMClassification

#print axioms EMClassification.actualCoverProjectedReach_fixedDiamondWord
