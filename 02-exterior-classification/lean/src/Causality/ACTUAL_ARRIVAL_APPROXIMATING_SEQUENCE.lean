import DOC_ACTUAL_FIRST_ARRIVAL_WINDOW
import Mathlib.Topology.Sequences

open Set Filter
open scoped Topology
namespace EMClassification

/-- Every lower-bounded nonempty set of genuine feasible times has an
approximating sequence in one fixed compact time window. This applies
to the times of the *lifted* chronological connections; one must not
use all projected feasible times in their place. -/
theorem actualArrival_approximatingSequence
    (S : Set ℝ) (a : ℝ) (ha : a ∈ S)
    (hpos : ∀ t ∈ S, 0 ≤ t) :
    0 ≤ sInf S ∧ ∃ u : ℕ → ℝ,
      (∀ n, u n ∈ S ∧ u n ∈ Icc 0 (a+1)) ∧
      Tendsto u atTop (𝓝 (sInf S)) := by
  have hlo : BddBelow S := ⟨0,hpos⟩
  have hn : S.Nonempty := ⟨a,ha⟩
  let C := S ∩ Icc (0 : ℝ) (a+1)
  have hC : sInf S ∈ closure C := by
    apply Metric.mem_closure_iff.mpr
    intro e he
    let d := min e 1
    have hd : 0 < d := lt_min he zero_lt_one
    obtain ⟨t,ht,hlt⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf S) hd)
    have hLt : sInf S ≤ t := csInf_le hlo ht
    have haL : sInf S ≤ a := csInf_le hlo ha
    refine ⟨t,⟨ht,hpos _ ht,?_⟩,?_⟩
    · have hd1 : d ≤ 1 := min_le_right _ _
      linarith
    · have hde : d ≤ e := min_le_left _ _
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hLt)]
      linarith
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hC
  exact ⟨le_csInf hn hpos,u,hu,ht⟩

end EMClassification

#print axioms EMClassification.actualArrival_approximatingSequence
