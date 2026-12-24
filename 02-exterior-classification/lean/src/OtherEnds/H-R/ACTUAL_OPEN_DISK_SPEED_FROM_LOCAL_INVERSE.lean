import TOD6_OTHER_END_ACTUAL_PATH_LOCAL_SPEED_GLOBAL_DISTANCE_R2
import TOD6_OTHER_END_ACTUAL_DISK_PREFIX_ANNULUS_PRICE_R2
open Set Filter Function Metric Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [NormedAddCommGroup X]

/-- The continuation radius may go through arbitrarily many signed root
charts. Centered local speed with a common constant pays one global
Cartesian annulus up to its first possible stopping time. -/
theorem other_end_actual_open_disk_speed_and_annulus_from_local_inverse
    (G : ℝ → X) (x : X) {b L : ℝ} (hb : b ≤ 1) (hL : 0 ≤ L) (h0 : G 0 = x)
    (hC : ContinuousOn G (Ico 0 b))
    (hLocal : ∀ t ∈ Ico 0 b, ∃ ε > 0,
      ∀ s ∈ Ico 0 b, |s-t| < ε → dist (G s) (G t) ≤ L*|s-t|) :
    (∀ s ∈ Ico 0 b, ∀ t ∈ Ico 0 b, dist (G s) (G t) ≤ L*dist s t) ∧
    ∀ t ∈ Ico 0 b, ‖x‖-L ≤ ‖G t‖ ∧ ‖G t‖ ≤ ‖x‖+L := by
  have hStep (s : ℝ) (hs : s ∈ Ico 0 b) (t : ℝ) (ht : t ∈ Ico 0 b) (hst : s ≤ t) :
      dist (G t) (G s) ≤ L*dist t s := by
    have hSub : Icc s t ⊆ Ico 0 b := fun _ h => ⟨hs.1.trans h.1,h.2.trans_lt ht.2⟩
    have h := other_end_actual_path_uniform_local_speed_gives_global_distance s t L hst G
      (hC.mono hSub) (fun q hq => by
        obtain ⟨ε,hε,hE⟩ := hLocal q (hSub hq)
        exact ⟨ε,hε,fun r hr => hE r (hSub hr)⟩)
    simpa only [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst)] using h
  have hGlobal (s : ℝ) (hs : s ∈ Ico 0 b) (t : ℝ) (ht : t ∈ Ico 0 b) :
      dist (G s) (G t) ≤ L*dist s t := by
    rcases le_total t s with h | h
    · exact hStep t ht s hs h
    · simpa only [dist_comm] using hStep s hs t ht h
  exact ⟨hGlobal, other_end_actual_disk_prefix_remains_in_closed_cartesian_annulus G x b L hb hL h0 hGlobal⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_open_disk_speed_and_annulus_from_local_inverse
