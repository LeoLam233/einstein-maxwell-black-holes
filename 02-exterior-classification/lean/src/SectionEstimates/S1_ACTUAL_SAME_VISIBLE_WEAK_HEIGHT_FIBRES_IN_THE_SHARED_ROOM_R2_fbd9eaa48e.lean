import TOD4_TOD5_S1_ACTUAL_CLOSED_VISIBLE_BASE_IS_EXACTLY_THE_CLOSURE_OF_ITS_POSITIVE_GAP_IN_THE_SAME_REAL_TRANSVERSE_WINDOW_R2

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- After the actual positive-gap fibres have been compared
in the larger shared temporal rooms, continuity identifies
the weak graph on their genuine relative closed visible
base as well. This uses density of that *same* selected open
base, not an added comparison graph or a new label. -/
theorem actualS1_same_native_height_agreement_extends_from_positive_visible_base_to_every_true_collapsed_shared_fibre
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (D U V : Set X) (Uo : IsOpen U) (Vo : IsOpen V) (f g : X→Y)
    (FC : ContinuousOn f (U∩closure D)) (GC : ContinuousOn g (V∩closure D))
    (agree : EqOn f g ((U∩V)∩D)) :
    EqOn f g ((U∩V)∩closure D) := by
  intro p P
  let O := U∩V
  let A := O∩D
  have Oo : IsOpen O := Uo.inter Vo
  have Pcl : p∈closure A := by
    apply mem_closure_iff_nhds.mpr
    intro B BN
    obtain ⟨x,X,D'⟩ := mem_closure_iff_nhds.mp P.2 (B∩O)
      (inter_mem BN (Oo.mem_nhds P.1))
    exact ⟨x,X.1,X.2,D'⟩
  let _ : (𝓝[A] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp Pcl
  have Cf : ContinuousWithinAt f A p := (FC p ⟨P.1.1,P.2⟩).mono
    (fun _ X=>⟨X.1.1,subset_closure X.2⟩)
  have Cg : ContinuousWithinAt g A p := (GC p ⟨P.1.2,P.2⟩).mono
    (fun _ X=>⟨X.1.2,subset_closure X.2⟩)
  have FG : f=ᶠ[𝓝[A] p] g := (show ∀ᶠ x in 𝓝[A] p,x∈A from self_mem_nhdsWithin).mono agree
  exact tendsto_nhds_unique (Cf.tendsto.congr' FG) Cg.tendsto

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_native_height_agreement_extends_from_positive_visible_base_to_every_true_collapsed_shared_fibre
