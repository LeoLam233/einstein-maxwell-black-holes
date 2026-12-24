import C30RSeatSpin.OriginalPhysicalAFiniteFamilyOfActualAngularChartMovesGivesOneContinuousOriginalPointWriterNearTheWholeZeroSection

/-! Shrink the actual finite point writer once around the whole compact
physical unit-direction family and an arbitrary open original
relation (for example the common hemisphere). Opposite velocities
read the reverse real parameter in this very same writer. No separate
choice of positive and negative charts is made. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace ActualNativeSupportedAngularMove
variable {X Z E : Type*} [TopologicalSpace X] [TopologicalSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b : C(Z,X)}
local notation "Move" => ActualNativeSupportedAngularMove (E:=E) b

theorem the_same_actual_chart_move_reverses_its_written_real_parameter_when_and_only_as_its_velocity_is_negated
    (G : Move) (i : Z→Z) (hv : ∀z,G.velocity (i z)=-G.velocity z)
    (t : ℝ) (z : Z) (x : X) :
    G.actualNativeMove (-t,z,x)=G.actualNativeMove (t,i z,x) := by
  classical
  have slot : G.actualShiftSlot (-t,z,x)=G.actualShiftSlot (t,i z,x) := by
    change G.room x+(-t)•G.velocity z=G.room x+t•G.velocity (i z)
    rw [hv,neg_smul,smul_neg]
  have h : (-t,z,x)∈G.actualShiftChartDomain↔(t,i z,x)∈G.actualShiftChartDomain := by
    change (x∈G.room.source ∧ G.actualShiftSlot (-t,z,x)∈G.room.target) ↔
      (x∈G.room.source ∧ G.actualShiftSlot (t,i z,x)∈G.room.target)
    rw [slot]
  by_cases left : (-t,z,x)∈G.actualShiftChartDomain
  · rw [G.actual_native_move_has_its_own_true_value_in_its_actual_chart_domain _ left,
      G.actual_native_move_has_its_own_true_value_in_its_actual_chart_domain _ (h.1 left),slot]
  · simp only [actualNativeMove,left,show (t,i z,x)∉G.actualShiftChartDomain from fun hr=>left (h.2 hr),ite_false]

theorem the_same_finite_native_writer_reads_the_opposite_family_by_reversing_its_original_real_parameter
    (S : List Move) (i : Z→Z) (base : ∀z,b (i z)=b z)
    (flip : ∀G∈S,∀z,G.velocity (i z)=-G.velocity z) :
    ∀t z,actualFiniteOriginalAngularPointWriter S (-t,z)=actualFiniteOriginalAngularPointWriter S (t,i z) := by
  induction S with
  | nil =>
    intro t z
    exact (base z).symm
  | cons G tail ih =>
    intro t z
    change G.actualNativeMove (-t,z,actualFiniteOriginalAngularPointWriter tail (-t,z))=
      G.actualNativeMove (t,i z,actualFiniteOriginalAngularPointWriter tail (t,i z))
    rw [ih (fun H hb=>flip H (List.mem_cons_of_mem G hb)) t z]
    exact G.the_same_actual_chart_move_reverses_its_written_real_parameter_when_and_only_as_its_velocity_is_negated
      i (flip G List.mem_cons_self) t z _

theorem the_same_actual_finite_angular_writer_owns_a_uniform_open_time_strip_in_every_physical_relation_around_its_own_compact_zero_family
    [CompactSpace Z] (S : List Move) (V : Set (Z×X)) (Vo : IsOpen V)
    (initial : ∀z,(z,b z)∈V) :
    ∃ d : ℝ,0<d ∧
      ∀t z,|t|<d →
        (t,z)∈actualFiniteOriginalAngularMoveDomain S ∧
        (z,actualFiniteOriginalAngularPointWriter S (t,z))∈V := by
  obtain ⟨OO,C,center,atBase⟩ := the_same_finite_original_angular_moves_have_one_open_continuous_domain_around_the_entire_zero_section S
  let D := actualFiniteOriginalAngularMoveDomain S
  let f (p : ℝ×Z) := (p.2,actualFiniteOriginalAngularPointWriter S p)
  have fc : ContinuousOn f D := continuous_snd.continuousOn.prodMk C
  let N := D∩f ⁻¹' V
  have No : IsOpen N := fc.isOpen_inter_preimage OO Vo
  have Nbase : ({0}:Set ℝ)×ˢ(univ:Set Z)⊆N := by
    rintro ⟨t,z⟩ ⟨ht,_⟩
    have e : t=0 := mem_singleton_iff.mp ht
    subst t
    refine ⟨center z,?_⟩
    change (z,actualFiniteOriginalAngularPointWriter S (0,z))∈V
    rw [atBase]
    exact initial z
  obtain ⟨U,T,Uo,_,U0,Tall,inc⟩ := generalized_tube_lemma
    (isCompact_singleton : IsCompact ({0}:Set ℝ)) (isCompact_univ : IsCompact (univ:Set Z)) No Nbase
  obtain ⟨d,d0,ballU⟩ := Metric.isOpen_iff.mp Uo 0 (U0 (by simp))
  refine ⟨d,d0,?_⟩
  intro t z ht
  have exactBall : t∈Metric.ball (0:ℝ) d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact ht
  exact inc ⟨ballU exactBall,Tall (mem_univ _)⟩

end ActualNativeSupportedAngularMove
#print axioms ActualNativeSupportedAngularMove.the_same_finite_native_writer_reads_the_opposite_family_by_reversing_its_original_real_parameter
#print axioms ActualNativeSupportedAngularMove.the_same_actual_finite_angular_writer_owns_a_uniform_open_time_strip_in_every_physical_relation_around_its_own_compact_zero_family
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
