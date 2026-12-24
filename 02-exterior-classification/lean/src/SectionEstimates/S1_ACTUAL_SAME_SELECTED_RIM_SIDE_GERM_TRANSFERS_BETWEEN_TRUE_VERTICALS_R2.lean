import TOD4_S1_ACTUAL_CLOSED_OLD_CUT_PHYSICAL_ENDPOINT_WRITES_RIM_SIDE
import TOD4_TOD5_S1_ACTUAL_VISIBLE_WEAK_GRAPH_REUSES_ONE_RETAINED_ORIGINAL_PAIR_OF_SIDES_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A horizon contact read by the old graph is preserved when
the true vertical is changed in the same selected label window.
At an actual closure point use the original chronological sides.
Away from the old closure a single connected true exterior
patch cannot change its side. -/
theorem ClassificationInput.actualS1_same_original_rim_contact_side_transfers_to_second_true_vertical
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (S0 : ActualS1RetainedOriginalSides H a)
    (future : ∀ x y : H.outside,Chronological H.g H.timeDirection x.val y.val→x∈S0.future→y∈S0.future)
    (past : ∀ x y : H.outside,Chronological H.g H.timeDirection x.val y.val→y∈S0.past→x∈S0.past)
    (p : M) (f g : ℝ→H.outside) (s t : ℝ) :
    let K := closure ((Subtype.val : H.outside→M) '' H.cutComponent a)
    (p∉K→∃ V : Set H.outside,IsPreconnected V ∧ Disjoint V (H.cutComponent a) ∧
      (∀ᶠ x in 𝓝[<] s,f x∈V) ∧ (∀ᶠ x in 𝓝[<] t,g x∈V)) →
    (∀ᶠ x in 𝓝[<] t,Chronological H.g H.timeDirection (g x).val p) →
    (∀ᶠ x in 𝓝[<] s,f x∈S0.past) →
    ∀ᶠ x in 𝓝[<] t,g x∈S0.past := by
  intro K V chron first
  by_cases Kp : p∈K
  · exact chron.mono (fun x X=>
      (H.actualS1_original_timelike_rim_reads_closed_cut_side a S0.past S0.future
        S0.past_cut S0.future_cut S0.cover future past p Kp (g x)).1 X)
  · obtain ⟨O,Oc,OD,F,G⟩ := V Kp
    have cov : O⊆S0.past∪S0.future := by
      intro x X
      have E : x∈S0.past∪S0.future∪H.cutComponent a := by
        rw [S0.cover]
        exact mem_univ _
      exact E.elim id (fun C=>(Set.disjoint_left.mp OD X C).elim)
    have start : (O∩S0.past).Nonempty := by
      obtain ⟨x,A,B⟩ := (F.and first).exists
      exact ⟨f x,A,B⟩
    have no : (O∩S0.future).Nonempty → False := by
      intro X
      obtain ⟨w,_,P,F⟩ := Oc S0.past S0.future S0.past_open S0.future_open cov start X
      exact Set.disjoint_left.mp S0.disjoint P F
    exact G.mono (fun x X=>(cov X).elim id (fun C=>(no ⟨g x,X,C⟩).elim))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_original_rim_contact_side_transfers_to_second_true_vertical
