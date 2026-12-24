import CAUSAL_ACTUAL_FIRST_ARRIVAL_LABEL_COMPRESSION_R2
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Set
namespace EMClassification

variable {X I : Type*} {J : X → X → Prop} {V : I → Set X}

/-- Concatenate the original ordered station words of consecutive
physical pieces, with the same actual common endpoint. -/
private theorem joinSubdivisions
    {a b c : X} {l r : List I}
    (hl : ActualLabelledReach J V a l b)
    (hr : ActualLabelledReach J V b r c) :
    ActualLabelledReach J V a (l ++ r) c := by
  induction hl with
  | nil => exact hr
  | cons ha hb hab _ ih => exact .cons ha hb hab (ih hr)


/-- Subdivide one actual closed parameter interval into a finite word of
station cores. Only the original ordered-parameter reach is used on
edges. A later compression therefore never invents new lifted edges. -/
theorem actualArrival_labelPath
    {X I : Type*} [TopologicalSpace X] (J : X → X → Prop)
    (V : I → Set X) (hV : ∀ i, IsOpen (V i))
    (c : Icc (0 : ℝ) 1 → X) (hc : Continuous c)
    (hcover : ∀ t, ∃ i, c t ∈ V i)
    (hJ : ∀ a b : Icc (0 : ℝ) 1, a.val ≤ b.val → J (c a) (c b)) :
    ∃ l, ActualLabelledReach J V (c ⟨0,le_rfl,zero_le_one⟩) (l : List I)
      (c ⟨1,zero_le_one,le_rfl⟩) := by
  let T := Icc (0 : ℝ) 1
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  let U (i : I) : Set T := c ⁻¹' V i
  have hU : ∀ i, IsOpen (U i) := fun i => (hV i).preimage hc
  have hcov : (univ : Set T) ⊆ ⋃ i, U i := fun t _ => mem_iUnion.mpr (hcover t)
  obtain ⟨d,hd,hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcov
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
  let N := n+1
  have hNr : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_succ n)
  have hstep : (1 : ℝ) / N < d := by simpa only [N,Nat.cast_succ] using hn
  let t (j : ℕ) (hj : j ≤ N) : T :=
    ⟨(j : ℝ) / N,div_nonneg (Nat.cast_nonneg j) hNr.le,
      (div_le_one hNr).mpr (by exact_mod_cast hj)⟩
  have ht0 : t 0 (Nat.zero_le N) = (⟨0,le_rfl,zero_le_one⟩ : T) := by
    apply Subtype.ext
    simp [t]
  have htN : t N le_rfl = (⟨1,zero_le_one,le_rfl⟩ : T) := by
    apply Subtype.ext
    exact div_self hNr.ne'
  have chain (j : ℕ) (hj : j ≤ N) :
      ∃ l, ActualLabelledReach J V (c (t 0 (Nat.zero_le N))) l (c (t j hj)) := by
    induction j with
    | zero => exact ⟨[],.nil _⟩
    | succ j ih =>
      have hj0 : j ≤ N := (Nat.le_succ j).trans hj
      obtain ⟨l,hl⟩ := ih hj0
      obtain ⟨i,hi⟩ := hball (t j hj0) (mem_univ _)
      have h0 : t j hj0 ∈ U i := hi (Metric.mem_ball_self hd)
      have hd' : dist (t (j+1) hj) (t j hj0) < d := by
        change dist (((j+1 : ℕ) : ℝ) / N) ((j : ℝ) / N) < d
        rw [Real.dist_eq,← sub_div,Nat.cast_succ,add_sub_cancel_left,
          abs_of_nonneg (div_nonneg zero_le_one hNr.le)]
        exact hstep
      have h1 := hi (Metric.mem_ball.mpr hd')
      have hmono : (t j hj0).val ≤ (t (j+1) hj).val := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hNr.le
      have hlast : ActualLabelledReach J V (c (t j hj0)) [i] (c (t (j+1) hj)) :=
        .cons h0 h1 (hJ _ _ hmono) (.nil _)
      exact ⟨l ++ [i],joinSubdivisions hl hlast⟩
  simpa only [ht0,htN] using chain N le_rfl

end EMClassification

#print axioms EMClassification.actualArrival_labelPath
