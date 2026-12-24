import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Set Filter Function Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [MetricSpace X]

/-- Local lifts with one common speed cap give the endpoint bound without
a common radius for their genuine local inverse charts. -/
theorem other_end_actual_path_uniform_local_speed_gives_global_distance
    (a b L : ℝ) (hab : a ≤ b) (F : ℝ → X)
    (hF : ContinuousOn F (Icc a b))
    (hLocal : ∀ t ∈ Icc a b, ∃ ε > 0,
      ∀ s ∈ Icc a b, |s-t| < ε → dist (F s) (F t) ≤ L*|s-t|) :
    dist (F b) (F a) ≤ L*(b-a) := by
  let I := ↥(Icc a b)
  let A : Set I := {t | dist (F t) (F a) ≤ L*((t:ℝ)-a)}
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hF' : Continuous (fun t : I => F t) := continuousOn_iff_continuous_domRestrict.mp hF
  have hA : IsClosed A := isClosed_le (hF'.dist continuous_const)
    (continuous_const.mul (continuous_subtype_val.sub continuous_const))
  have hK : IsCompact (Subtype.val '' A) := hA.isCompact.image continuous_subtype_val
  have hN : (Subtype.val '' A).Nonempty := by
    refine ⟨a,⟨⟨a,⟨le_rfl,hab⟩⟩,?_,rfl⟩⟩
    change dist (F a) (F a) ≤ L*(a-a)
    simp
  obtain ⟨c,hc,hMax⟩ := hK.exists_isGreatest hN
  obtain ⟨u,hu,rfl⟩ := hc
  change dist (F u.val) (F a) ≤ L*(u.val-a) at hu
  have hcB : u.val ≤ b := u.property.2
  by_cases hEq : u.val = b
  · simpa only [hEq] using hu
  · have hlt : u.val < b := lt_of_le_of_ne hcB hEq
    obtain ⟨ε,hε,hLoc⟩ := hLocal u.val u.property
    let δ := min ε (b-u.val)/2
    have hδ : 0 < δ := half_pos (lt_min hε (sub_pos.mpr hlt))
    have hδ₁ : δ < ε := (half_lt_self (lt_min hε (sub_pos.mpr hlt))).trans_le (min_le_left _ _)
    have hδ₂ : δ ≤ b-u.val := (half_lt_self (lt_min hε (sub_pos.mpr hlt))).le.trans (min_le_right _ _)
    let v : ℝ := u.val+δ
    have hv : v ∈ Icc a b := ⟨by dsimp [v]; linarith [u.property.1],by dsimp [v]; linarith⟩
    have hvδ : |v-u.val| = δ := by rw [show v-u.val = δ by dsimp [v]; ring,abs_of_pos hδ]
    have hPrice := hLoc v hv (by rw [hvδ]; exact hδ₁)
    have hV : dist (F v) (F a) ≤ L*(v-a) := by
      have hTriangle := dist_triangle (F v) (F u.val) (F a)
      rw [hvδ] at hPrice
      dsimp only [v]
      linarith
    have hMax' := hMax (show v ∈ Subtype.val '' A from ⟨⟨v,hv⟩,hV,rfl⟩)
    exact False.elim (not_lt_of_ge hMax' (lt_add_of_pos_right _ hδ))

end
end EMClassification
#print axioms EMClassification.other_end_actual_path_uniform_local_speed_gives_global_distance