import CAUSAL_ACTUAL_ARRIVAL_LABEL_SUBDIVISION_R2

open Set
namespace EMClassification

/-- A transitive reflexive property of endpoint pairs follows from
its validity on short subarcs in an open cover. Each whole subarc,
not merely the pair of endpoints, lies in one chosen neighborhood. -/
theorem actual_interval_local_to_global
    {X : Type*} [TopologicalSpace X] (R : X → X → Prop)
    (hrefl : ∀ x, R x x)
    (htrans : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (V : X → Set X) (hV : ∀ x, IsOpen (V x)) (hxV : ∀ x, x ∈ V x)
    (f : ℝ → X) (hf : ContinuousOn f (Icc (0:ℝ) 1))
    (hlocal : ∀ x : X, ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → a < b →
      MapsTo f (Icc a b) (V x) → R (f a) (f b)) :
    R (f 0) (f 1) := by
  let T := Icc (0 : ℝ) 1
  let c : T → X := fun t => f t.val
  have hc : Continuous c := continuousOn_iff_continuous_domRestrict.mp hf
  have hcover : ∀ t : T, ∃ i, c t ∈ V i := fun t => ⟨c t,hxV _⟩
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  let U (i : X) : Set T := c ⁻¹' V i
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
      R (c (t 0 (Nat.zero_le N))) (c (t j hj)) := by
    induction j with
    | zero => exact hrefl _
    | succ j ih =>
      have hj0 : j ≤ N := (Nat.le_succ j).trans hj
      obtain ⟨i,hi⟩ := hball (t j hj0) (mem_univ _)
      have hd' : dist (t (j+1) hj) (t j hj0) < d := by
        change dist (((j+1 : ℕ) : ℝ) / N) ((j : ℝ) / N) < d
        rw [Real.dist_eq,← sub_div,Nat.cast_succ,add_sub_cancel_left,
          abs_of_nonneg (div_nonneg zero_le_one hNr.le)]
        exact hstep

      have hmono : (t j hj0).val < (t (j+1) hj).val :=
        div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self j) hNr
      apply htrans (ih hj0)
      apply hlocal i _ _ (t j hj0).property.1 (t (j+1) hj).property.2 hmono
      intro r hr
      let u : T := ⟨r,(t j hj0).property.1.trans hr.1,hr.2.trans (t (j+1) hj).property.2⟩
      have hnear : dist u (t j hj0) < d := by
        change dist r (t j hj0).val < d
        change dist (t (j+1) hj).val (t j hj0).val < d at hd'
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr.1)]
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hmono.le)] at hd'
        exact (sub_le_sub_right hr.2 _).trans_lt hd'
      exact hi (Metric.mem_ball.mpr hnear)
  have h := chain N le_rfl
  rw [ht0,htN] at h
  exact h

/-- Absorbing a nonempty timelike relation on either side of an
edge is a composable endpoint property. -/
def AbsorbsStrict {X : Type*} (C : X → X → Prop) (x y : X) : Prop :=
  (∀ z, C z x → C z y) ∧ (∀ z, C y z → C x z)

theorem AbsorbsStrict.refl {X : Type*} (C : X → X → Prop) (x : X) : AbsorbsStrict C x x :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem AbsorbsStrict.trans {X : Type*} {C : X → X → Prop} {x y z : X}
    (h : AbsorbsStrict C x y) (g : AbsorbsStrict C y z) : AbsorbsStrict C x z :=
  ⟨fun _ a => g.1 _ (h.1 _ a),fun _ a => h.2 _ (g.2 _ a)⟩

end EMClassification
#print axioms EMClassification.actual_interval_local_to_global
#print axioms EMClassification.AbsorbsStrict.refl
#print axioms EMClassification.AbsorbsStrict.trans
