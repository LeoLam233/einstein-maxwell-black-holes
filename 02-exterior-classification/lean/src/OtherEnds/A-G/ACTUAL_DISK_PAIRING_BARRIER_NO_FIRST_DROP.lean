import TOD6_OTHER_END_ACTUAL_PATH_LOCAL_SPEED_GLOBAL_DISTANCE_R2
import Mathlib.Topology.Order.IntermediateValue
open Set Filter Function
open scoped Topology
namespace EMClassification

/-- A continuous pairing cannot be the first to lose its strict
inward reserve: local path-speed estimates are only used on the
portion where that reserve is still available. -/
theorem other_end_actual_disk_pairing_barrier_cannot_first_drop
    (f : ℝ → ℝ) (b a C : ℝ) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Icc 0 b)) (hStart : a+C*b < f 0)
    (hLocal : ∀ c ∈ Icc 0 b, (∀ t ∈ Icc 0 c, a ≤ f t) →
      ∀ t ∈ Icc 0 c, ∃ ε > 0, ∀ s ∈ Icc 0 c,
        |s-t| < ε → dist (f s) (f t) ≤ C*|s-t|) :
    ∀ t ∈ Icc 0 b, a < f t := by
  let J := ↥(Icc (0:ℝ) b)
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let Bad : Set J := {t | f t.val ≤ a}
  have hfc : Continuous (fun t : J => f t.val) := continuousOn_iff_continuous_domRestrict.mp hf
  have hB : IsClosed Bad := isClosed_le hfc continuous_const
  have hK : IsCompact (Subtype.val '' Bad) := hB.isCompact.image continuous_subtype_val
  intro t ht
  by_contra! hBad
  have htB : t ∈ Subtype.val '' Bad := ⟨⟨t,ht⟩,hBad,rfl⟩
  obtain ⟨c,hc0,hcLeast⟩ := hK.exists_isLeast ⟨t,htB⟩
  obtain ⟨⟨d,hd⟩,hdBad,rfl⟩ := hc0
  change f d ≤ a at hdBad
  have ha0 : a < f 0 := (le_add_of_nonneg_right (mul_nonneg hC hb)).trans_lt hStart
  have hdc (u : ℝ) (hu : u ∈ Icc 0 d) : a ≤ f u := by
    by_contra! hUnder
    obtain ⟨w,hw,hEq⟩ := intermediate_value_Icc' hu.1
      (hf.mono (Icc_subset_Icc le_rfl (hu.2.trans hd.2))) ⟨hUnder.le,ha0.le⟩
    have hwB : w ∈ Subtype.val '' Bad :=
      ⟨⟨w,hw.1,hw.2.trans (hu.2.trans hd.2)⟩,hEq.le,rfl⟩
    have hwlt : w < u := lt_of_le_of_ne hw.2 (by intro e; exact (not_lt_of_ge ((congrArg f e).symm.trans hEq).ge) hUnder)
    exact (not_lt_of_ge (hcLeast hwB)) (hwlt.trans_le hu.2)
  have hD := other_end_actual_path_uniform_local_speed_gives_global_distance 0 d C hd.1 f
    (hf.mono (Icc_subset_Icc le_rfl hd.2)) (hLocal d hd hdc)
  rw [Real.dist_eq,sub_zero] at hD
  have hPrice := hD.trans (mul_le_mul_of_nonneg_left hd.2 hC)
  linarith only [(abs_le.mp hPrice).1,hdBad,hStart]

end EMClassification
#print axioms EMClassification.other_end_actual_disk_pairing_barrier_cannot_first_drop
