import TOD4_S1_ACTUAL_TEMPORAL_LOCAL_CLOCK_ON_UNIT_CAUSAL
import TOD4_S1_ACTUAL_VERTICAL_ORBIT_COMPACT_NONRETURN_R2

/-! A compact tube calculation, not an assumption of a positive
coordinate pace along the limiting widened paths. The same written
clock works for nearby base points and all sufficiently close cones. -/
namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology
noncomputable section

theorem actualS1_temporal_unit_clock_persists_on_joint_widening
    {P : Type*} [TopologicalSpace P]
    (p₀ : P) (Q F : P×SpaceTimeModel→ℝ) (C : Continuous Q) (D : Continuous F)
    (ℓ : SpaceTimeModel→L[ℝ]ℝ) (c : ℝ) (c0 : 0<c)
    (initial : ∀ u : SpaceTimeModel,‖u‖=1→Q (p₀,u)≤0→F (p₀,u)≤0→c≤ℓ u) :
    ∃ U : Set P,IsOpen U ∧ p₀∈U ∧
      ∀ p∈U,∀ u : SpaceTimeModel,‖u‖=1→Q (p,u)≤0→F (p,u)≤0→c/2<ℓ u := by
  let A := {z : P×SpaceTimeModel | c/2<ℓ z.2}
  let N := A ∪ {z | 0<Q z} ∪ {z | 0<F z}
  have Ao : IsOpen A := isOpen_lt continuous_const (ℓ.continuous.comp continuous_snd)
  have No : IsOpen N := (Ao.union (isOpen_lt continuous_const C)).union
    (isOpen_lt continuous_const D)
  let K := sphere (0:SpaceTimeModel) 1
  have Kc : IsCompact K := isCompact_sphere _ _
  have H : ({p₀}:Set P)×ˢK⊆N := by
    rintro ⟨p,u⟩ ⟨P0,U⟩
    have pp : p=p₀ := mem_singleton_iff.mp P0
    subst p
    have U0 : ‖u‖=1 := by simpa only [K,mem_sphere,dist_eq_norm,sub_zero] using U
    by_cases X : 0<Q (p₀,u)
    · exact Or.inl (Or.inr X)
    · by_cases Y : 0<F (p₀,u)
      · exact Or.inr Y
      · exact Or.inl (Or.inl ((half_lt_self c0).trans_le
          (initial u U0 (le_of_not_gt X) (le_of_not_gt Y))))
  obtain ⟨U,W,Uo,_,PU,KW,UW⟩ := generalized_tube_lemma isCompact_singleton Kc No H
  refine ⟨U,Uo,PU (mem_singleton _),?_⟩
  intro p P u U0 X Y
  have K0 : u∈K := by simpa only [K,mem_sphere,dist_eq_norm,sub_zero] using U0
  rcases (show (p,u)∈N from UW ⟨P,KW K0⟩) with (H|R)|T
  · exact H
  · exact (X.not_gt R).elim
  · exact (Y.not_gt T).elim

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_temporal_unit_clock_persists_on_joint_widening