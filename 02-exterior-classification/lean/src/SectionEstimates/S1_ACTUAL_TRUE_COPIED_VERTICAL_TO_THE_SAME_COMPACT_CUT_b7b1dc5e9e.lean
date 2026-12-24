import TOD4_S1_ACTUAL_SHORT_VERTICAL_NONRETURN_ONLY_NATIVE_ROOM
import TOD4_S1_ACTUAL_DISTINGUISHED_OLD_CUT_ORIGINAL_CHRONOLOGY_AND_RIM_R3

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A long return of the actual vertical motion in the separated
copy would give a true timelike relation between original projected
points of the compact cut. This covers both signed time directions,
including different labels with identical original projection. -/
theorem actualS1_same_short_copied_vertical_has_no_long_returns_near_its_original_achronal_projection
    {X M : Type*} [TopologicalSpace X] [T2Space X]
    (π : X→M) (Chron : M→M→Prop) (K W : Set X)
    (Kc : IsCompact K) (Wo : IsOpen W) (KW : K⊆W)
    (achronal : ∀ a∈K,∀ b∈K,¬Chron (π a) (π b))
    (ρ R : ℝ) (_ρ0 : 0<ρ)
    (φ : Icc (-R) R×W→X) (φC : Continuous φ)
    (past : ∀ (t : Icc (-R) R) (a : W),t.val<0→Chron (π (φ (t,a))) (π a.val))
    (future : ∀ (t : Icc (-R) R) (a : W),0<t.val→Chron (π a.val) (π (φ (t,a)))) :
    ∃ U : Set X,IsOpen U∧K⊆U∧U⊆W∧
      ∀ (t : Icc (-R) R) (a b : W),a.val∈U→b.val∈U→φ (t,a)=b.val→|t.val|<ρ := by
  let I := Icc (-R) R∩{t : ℝ | ρ≤|t|}
  have Ic : IsCompact I := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  let f (q : I×W) : Icc (-R) R×W := (⟨q.1.val,q.1.property.1⟩,q.2)
  have fC : Continuous f :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  let g := φ∘f
  have gC : Continuous g := φC.comp fC
  have free (t : I) (a b : W) (A : a.val∈K) (B : b.val∈K) : g (t,a)≠b.val := by
    intro E
    have nz : t.val≠0 := by
      intro E'
      have Q := t.property.2
      change ρ≤|t.val| at Q
      rw [E',abs_zero] at Q
      exact (not_lt_of_ge Q) _ρ0
    rcases lt_or_gt_of_ne nz with T|T
    · have J := past ⟨t.val,t.property.1⟩ a T
      exact achronal b.val B a.val A (E ▸ J)
    · have J := future ⟨t.val,t.property.1⟩ a T
      exact achronal a.val A b.val B (E ▸ J)
  obtain ⟨U,Uo,KU,UW,no⟩ := actualS1_same_native_short_room_nonreturn_persists_near_compact_cut
    W K Wo Kc KW I Ic g gC free
  refine ⟨U,Uo,KU,UW,fun t a b A B E=>?_⟩
  by_contra N
  exact no ⟨t.val,t.property,le_of_not_gt N⟩ a b A B E

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_short_copied_vertical_has_no_long_returns_near_its_original_achronal_projection
