import TOD6_HORIZON_ACTUAL_COFINAL_SHIFT_GERM_ALGEBRA_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {Y : Type*} [TopologicalSpace Y]

/-- A common small time interval about zero suffices for shifts of
arbitrary sign and magnitude, with the new state remaining in the
same original cofinal tail at every finite step. -/
theorem horizon_actual_cofinal_shift_all_times
    (c : ℝ → Y) (ε : ℝ) (hε : 0 < ε)
    (hLocal : ∀ x ∈ horizonActualOneSidedPhaseTail c, ∀ s : ℝ, |s| < ε →
      ∃ y, HorizonActualCofinalShift c s x y) :
    ∀ x ∈ horizonActualOneSidedPhaseTail c, ∀ s : ℝ,
      ∃ y, HorizonActualCofinalShift c s x y := by
  intro x hx s
  obtain ⟨n,hn⟩ := exists_nat_gt (|s| / ε)
  have hnpos : 0 < (n:ℝ) := (div_nonneg (abs_nonneg _) hε.le).trans_lt hn
  let d := s/(n:ℝ)
  have hd : |d| < ε := by
    rw [show d = s/(n:ℝ) from rfl,abs_div,abs_of_pos hnpos]
    exact (div_lt_iff₀ hnpos).mpr (by
      simpa only [mul_comm] using (div_lt_iff₀ hε).mp hn)
  have hN (m : ℕ) : ∃ y, HorizonActualCofinalShift c ((m:ℝ)*d) x y := by
    induction m with
    | zero => exact ⟨x,by simpa only [Nat.cast_zero,zero_mul] using HorizonActualCofinalShift.zero c x⟩
    | succ m ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨z,hz⟩ := hLocal y (hy.maps_tail hx) d hd
      refine ⟨z,?_⟩
      simpa only [Nat.cast_succ,add_mul,one_mul] using hy.add hz
  have hTime : (n:ℝ)*d = s := by
    dsimp only [d]
    field_simp [hnpos.ne']
  simpa only [hTime] using hN n

end
end EMClassification
#print axioms EMClassification.horizon_actual_cofinal_shift_all_times
