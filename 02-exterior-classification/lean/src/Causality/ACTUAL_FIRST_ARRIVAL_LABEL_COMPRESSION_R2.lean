import Mathlib.Data.List.Nodup

open Set
namespace EMClassification

/-- Labelled chains retain their two actual endpoint values and the actual
relation on each edge. A label witnesses both endpoints in one chosen set. -/
inductive ActualLabelledReach {X I : Type*} (J : X → X → Prop) (V : I → Set X) :
    X → List I → X → Prop
  | nil (x : X) : ActualLabelledReach J V x [] x
  | cons {i x y z l} : x ∈ V i → y ∈ V i → J x y →
      ActualLabelledReach J V y l z → ActualLabelledReach J V x (i :: l) z

namespace ActualLabelledReach

variable {X I : Type*} {J : X → X → Prop} {V : I → Set X}

theorem forgetLabels (hrefl : ∀ x, J x x) (htrans : ∀ ⦃ a b c : X ⦄, J a b → J b c → J a c)
    {x y : X} {l : List I} (h : ActualLabelledReach J V x l y) : J x y := by
  induction h with
  | nil x => exact hrefl x
  | cons _ _ hxy _ ih => exact htrans hxy ih

theorem splitAppend {x y : X} {a b : List I}
    (h : ActualLabelledReach J V x (a ++ b) y) :
    ∃ z, ActualLabelledReach J V x a z ∧ ActualLabelledReach J V z b y := by
  induction a generalizing x with
  | nil => exact ⟨x,.nil _,h⟩
  | cons i a ih =>
    cases h with
    | cons hx hz hxy htail =>
      obtain ⟨z,hleft,hright⟩ := ih htail
      exact ⟨z,.cons hx hz hxy hleft,hright⟩

private theorem splitListAtMem {i : I} {l : List I} (hi : i ∈ l) :
    ∃ a b : List I, l = a ++ i :: b := by
  induction l with
  | nil => simp at hi
  | cons j t ih =>
    rcases List.mem_cons.mp hi with he | ht
    · subst j
      exact ⟨[],t,rfl⟩
    · obtain ⟨a,b,e⟩ := ih ht
      exact ⟨j::a,b,congrArg (List.cons j) e⟩

/-- Remove all repeated labels by joining the endpoints of the repeated
labelled block. Endpoints are unchanged and every new edge is a composite
in precisely the original relation. This is not an arbitrary shortcut
between different topological sheets. -/
theorem compress (hrefl : ∀ x, J x x) (htrans : ∀ ⦃ a b c : X ⦄, J a b → J b c → J a c)
    {x y : X} {l : List I} (h : ActualLabelledReach J V x l y) :
    ∃ l' : List I, l'.Nodup ∧ ActualLabelledReach J V x l' y := by
  classical
  induction h with
  | nil x => exact ⟨[],List.nodup_nil,.nil _⟩
  | @cons i x y z l hx hy hxy hrest ih =>
    obtain ⟨k,hk,hkpath⟩ := ih
    by_cases hi : i ∈ k
    · obtain ⟨a,b,e⟩ := splitListAtMem hi
      rw [e] at hk hkpath
      obtain ⟨w,ha,ht⟩ := hkpath.splitAppend
      cases ht with
      | cons hwi hvi hwv htail =>
        have H := htrans hxy (htrans (ha.forgetLabels hrefl htrans) hwv)
        exact ⟨i::b,hk.of_append_right,.cons hx hvi H htail⟩
    · exact ⟨i::k,List.nodup_cons.mpr ⟨hi,hk⟩,.cons hx hy hxy hkpath⟩

end ActualLabelledReach
end EMClassification

#print axioms EMClassification.ActualLabelledReach.splitAppend
#print axioms EMClassification.ActualLabelledReach.compress
