import NULL_AREA_FULL_FIBER_CAP_R3
import NULL_AREA_RATIONAL_CUT_R5

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section

theorem rayCut_exists_real_monotone_exhaustion (c : ENNReal)
    (h : ∀ s : ℝ, 0 < s → ENNReal.ofReal s < c →
      ∃ q : ℚ, s < (q:ℝ) ∧ ENNReal.ofReal (q:ℝ) < c) :
    ∃ r : ℕ → ℝ, Monotone r ∧ (∀ n, 0 ≤ r n) ∧
      (∀ n, r n = 0 ∨ ENNReal.ofReal (r n) < c) ∧
      (⋃ n, Ioc 0 (r n)) = {s : ℝ | 0 < s ∧ ENNReal.ofReal s < c} := by
  classical
  let k : ℕ → NNReal := fun n =>
    match (Encodable.decode n : Option ℚ) with
    | none => 0
    | some q => if 0 < (q:ℝ) ∧ ENNReal.ofReal (q:ℝ) < c then Real.toNNReal q else 0
  let r₀ := fun n => (Finset.range n).sup k
  let r := fun n => (r₀ n : ℝ)
  have hk (n : ℕ) : k n = 0 ∨ ENNReal.ofReal (k n : ℝ) < c := by
    dsimp only [k]
    split
    · exact Or.inl rfl
    · split
      · rename_i q he hq
        exact Or.inr (by simpa only [Real.coe_toNNReal _ hq.1.le] using hq.2)
      · exact Or.inl rfl
  have hm : Monotone r := by
    intro i j hij
    exact_mod_cast (Finset.sup_mono (Finset.range_mono hij) : r₀ i ≤ r₀ j)
  have hr (n : ℕ) : r n = 0 ∨ ENNReal.ofReal (r n) < c := by
    by_cases hn : n = 0
    · subst n; exact Or.inl rfl
    · obtain ⟨j,hj,hmax⟩ := Finset.exists_mem_eq_sup
        (s:=Finset.range n) (f:=k) (show (Finset.range n).Nonempty from ⟨0,Finset.mem_range.mpr (Nat.pos_of_ne_zero hn)⟩)
      have he : r n = (k j : ℝ) := congrArg NNReal.toReal hmax
      rw [he]
      rcases hk j with hz | hl
      · exact Or.inl (by rw [hz]; rfl)
      · exact Or.inr hl
  refine ⟨r,hm,fun _ => NNReal.coe_nonneg _,hr,?_⟩
  ext s
  constructor
  · rintro hs
    obtain ⟨n,hns⟩ := mem_iUnion.mp hs
    have hn : r n ≠ 0 := ne_of_gt (hns.1.trans_le hns.2)
    exact ⟨hns.1,(ENNReal.ofReal_le_ofReal hns.2).trans_lt ((hr n).resolve_left hn)⟩
  · rintro ⟨hs,hc⟩
    obtain ⟨q,hq,hqc⟩ := h s hs hc
    let j := Encodable.encode q
    have hkj : k j = Real.toNNReal q := by
      simp only [j,k,Encodable.encodek]
      exact ite_eq_left ⟨hs.trans hq,hqc⟩
    have hle : k j ≤ r₀ (j+1) := Finset.le_sup
      (f:=k) (Finset.mem_range.mpr (Nat.lt_succ_self j))
    apply mem_iUnion.mpr
    refine ⟨j+1,hs,hq.le.trans ?_⟩
    have he : (k j : ℝ) = q := by rw [hkj,Real.coe_toNNReal _ (hs.trans hq).le]
    rw [← he]
    exact_mod_cast hle

end
end EMClassification
#print axioms EMClassification.rayCut_exists_real_monotone_exhaustion
