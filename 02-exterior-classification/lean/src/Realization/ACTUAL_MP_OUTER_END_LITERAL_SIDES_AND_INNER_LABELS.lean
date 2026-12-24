import TOD2_REALIZATION_ACTUAL_MP_CARTESIAN_LABELLED_ENDS_R6

/-! Keep the original exterior label, not only its total cardinality.
Every cofinal Cartesian sphere lies on the same literal outer end. -/
namespace EMClassification.ConverseGlue
open Set Function Metric Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000

theorem actual_MP_original_Cartesian_outer_label_in_every_true_compact_end_side
    {I:Type*} [Fintype I] (c:I→SpaceModel) (R d:ℝ) (R0:0≤R) (d0:0<d)
    (far:∀j,‖c j‖+d≤R) (sep:∀i j,i≠j→2*d≤dist (c i) (c j)) :
    ∃ E:Option I≃TopologicalEnd (ActualMPOriginalCartesianPunctures c),
      ∀V:{W:Set (ActualMPOriginalCartesianPunctures c) // IsCompact W},
        ∃a:ℝ,∀x:ActualMPOriginalCartesianPunctures c,a<‖x.val‖→x∈(E none).side V := by
  obtain ⟨E,H⟩:=actual_original_punctured_Cartesian_cut_has_exactly_original_labelled_ends
    c R d R0 d0 far sep
  refine ⟨E,?_⟩
  intro V
  obtain ⟨n,N⟩:=actual_mp_Cartesian_annular_core_is_cofinal c R d V.val V.property
  refine ⟨R+(n:ℝ),fun x hx=>?_⟩
  let K : {W:Set (ActualMPOriginalCartesianPunctures c) // IsCompact W}:=
    ⟨actualMPCartesianAnnularCore c R d n,actual_mp_Cartesian_annular_core_is_compact c R d d0 n⟩
  have Q : x∈actualMPAnnularTail c R d n none:=hx
  have F : x∈(E none).side K := (H none n).symm ▸ Q
  exact (E none).compatible V K N F

def actualEndOtherLabelsEquivFromChosenOuter
    {I B:Type*} (e:Option I≃B) : I≃{x:B // x≠e none} := by
  refine Equiv.ofBijective (fun i=>⟨e (some i),fun h=>Option.some_ne_none _ (e.injective h)⟩) ?_
  constructor
  · intro i j H
    exact Option.some.inj (e.injective (congrArg Subtype.val H))
  · intro b
    obtain ⟨o,O⟩:=e.surjective b.val
    cases o with
    | none => exact (b.property O.symm).elim
    | some i => exact ⟨i,Subtype.ext O⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_MP_original_Cartesian_outer_label_in_every_true_compact_end_side
#print axioms EMClassification.ConverseGlue.actualEndOtherLabelsEquivFromChosenOuter
