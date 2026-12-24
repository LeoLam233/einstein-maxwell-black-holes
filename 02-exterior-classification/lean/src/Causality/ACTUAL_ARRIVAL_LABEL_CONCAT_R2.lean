import CAUSAL_ACTUAL_FIRST_ARRIVAL_LABEL_COMPRESSION_R2
import Mathlib.Logic.Relation

open Set
namespace EMClassification

variable {X I : Type*} {J P : X → X → Prop} {V : I → Set X}

/-- Concatenate the original ordered station words of consecutive
physical pieces, with the same actual common endpoint. -/
theorem ActualLabelledReach.joinWords
    {a b c : X} {l r : List I}
    (hl : ActualLabelledReach J V a l b)
    (hr : ActualLabelledReach J V b r c) :
    ActualLabelledReach J V a (l ++ r) c := by
  induction hl with
  | nil => exact hr
  | cons ha hb hab _ ih => exact .cons ha hb hab (ih hr)

/-- Parameter subdivisions of the supplied true pieces give one word
for their true finite-piece chain, and then one word with no repeated
stations. No uniform subdivision common to all curves is assumed. -/
theorem actualArrival_compressPhysicalChain
    (hrefl : ∀ x, J x x)
    (htrans : ∀ ⦃ a b c : X ⦄, J a b → J b c → J a c)
    (hpiece : ∀ ⦃ a b : X ⦄, P a b → ∃ l, ActualLabelledReach J V a l b)
    {a b : X} (h : Relation.ReflTransGen P a b) :
    ∃ l, l.Nodup ∧ ActualLabelledReach J V a l b := by
  have hw : ∃ l, ActualLabelledReach J V a l b := by
    induction h with
    | refl => exact ⟨[],.nil _⟩
    | tail _ hbc ih =>
      obtain ⟨l,hl⟩ := ih
      obtain ⟨r,hr⟩ := hpiece hbc
      exact ⟨l ++ r, hl.joinWords hr⟩
  obtain ⟨l,hl⟩ := hw
  exact hl.compress hrefl htrans

end EMClassification

#print axioms EMClassification.ActualLabelledReach.joinWords
#print axioms EMClassification.actualArrival_compressPhysicalChain
