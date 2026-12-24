import TOD4_TOD5_S1_ACTUAL_SAME_SELECTED_RIM_SIDE_GERM_TRANSFERS_BETWEEN_TRUE_VERTICALS_R2
import TOD4_S1_ACTUAL_ORIGINAL_TIMELIKE_PIECES_RETAIN_FUTURE_SIDE_R7

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- On each real ordinary horizon side, recharting the old weak
height keeps the relevant original open-side germ. Both
chronological inheritance rules are consequences of that one
original retained cut, not separately supplied assumptions. -/
theorem ClassificationInput.actualS1_same_original_ordinary_rim_both_contacts_retain_fixed_cut_side_under_rechart
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (S0 : ActualS1RetainedOriginalSides H a)
    (p : M) (f g : ℝ→H.outside) (s t : ℝ) :
    let K := closure ((Subtype.val : H.outside→M) '' H.cutComponent a)
    ((p∉K→∃ V : Set H.outside,IsPreconnected V ∧ Disjoint V (H.cutComponent a) ∧
        (∀ᶠ x in 𝓝[<] s,f x∈V) ∧ (∀ᶠ x in 𝓝[<] t,g x∈V)) →
      (∀ᶠ x in 𝓝[<] t,Chronological H.g H.timeDirection (g x).val p) →
      (∀ᶠ x in 𝓝[<] s,f x∈S0.past) → ∀ᶠ x in 𝓝[<] t,g x∈S0.past) ∧
    ((p∉K→∃ V : Set H.outside,IsPreconnected V ∧ Disjoint V (H.cutComponent a) ∧
        (∀ᶠ x in 𝓝[>] s,f x∈V) ∧ (∀ᶠ x in 𝓝[>] t,g x∈V)) →
      (∀ᶠ x in 𝓝[>] t,Chronological H.g H.timeDirection p (g x).val) →
      (∀ᶠ x in 𝓝[>] s,f x∈S0.future) → ∀ᶠ x in 𝓝[>] t,g x∈S0.future) := by
  intro K
  have signs (x y : H.outside) (R : Chronological H.g H.timeDirection x.val y.val) :=
    H.actualS1_finite_original_timelike_pieces_preserve_both_cut_sides a S0.past S0.future
      S0.past_open S0.future_open S0.disjoint S0.cover S0.clocks x y R
  have forward (x y : H.outside) (R : Chronological H.g H.timeDirection x.val y.val) :
    x∈S0.future→y∈S0.future := (signs x y R).1
  have backward (x y : H.outside) (R : Chronological H.g H.timeDirection x.val y.val) :
    y∈S0.past→x∈S0.past := (signs x y R).2
  refine ⟨H.actualS1_same_original_rim_contact_side_transfers_to_second_true_vertical
    a S0 forward backward p f g s t,?_⟩
  intro V chron first
  by_cases Kp : p∈K
  · exact chron.mono (fun x X=>
      (H.actualS1_original_timelike_rim_reads_closed_cut_side a S0.past S0.future
        S0.past_cut S0.future_cut S0.cover forward backward p Kp (g x)).2 X)
  · obtain ⟨O,Oc,OD,F,G⟩ := V Kp
    have cov : O⊆S0.past∪S0.future := by
      intro x X
      have E : x∈S0.past∪S0.future∪H.cutComponent a := by
        rw [S0.cover]
        exact mem_univ _
      exact E.elim id (fun C=>(Set.disjoint_left.mp OD X C).elim)
    have start : (O∩S0.future).Nonempty := by
      obtain ⟨x,A,B⟩ := (F.and first).exists
      exact ⟨f x,A,B⟩
    have no : (O∩S0.past).Nonempty → False := by
      intro X
      obtain ⟨w,_,P,F⟩ := Oc S0.past S0.future S0.past_open S0.future_open cov X start
      exact Set.disjoint_left.mp S0.disjoint P F
    exact G.mono (fun x X=>(cov X).elim (fun C=>(no ⟨g x,X,C⟩).elim) id)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_original_ordinary_rim_both_contacts_retain_fixed_cut_side_under_rechart
