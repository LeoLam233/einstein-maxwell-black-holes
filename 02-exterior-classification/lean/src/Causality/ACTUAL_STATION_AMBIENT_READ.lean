import Mathlib.Topology.Constructions

open Set
namespace EMClassification

/-- Read a point of the ambient image of a relative station back in
that very station. This is the inverse of two subtype inclusions, not
a selection of a different ambient event. -/
def actualStationAmbientRead
    {X : Type*} (D : Set X) (N : Set D) (z : (Subtype.val '' N : Set X)) : N :=
  let w : D := ⟨z.val,by
    obtain ⟨v,_,hv⟩ := z.property
    exact hv ▸ v.property⟩
  ⟨w,by
    obtain ⟨v,hv,he⟩ := z.property
    have e : w = v := Subtype.ext he.symm
    exact e.symm ▸ hv⟩

theorem actualStationAmbientRead_val
    {X : Type*} (D : Set X) (N : Set D) (z : (Subtype.val '' N : Set X)) :
    (actualStationAmbientRead D N z).val.val = z.val := rfl

theorem actualStationAmbientRead_continuous
    {X : Type*} [TopologicalSpace X] (D : Set X) (N : Set D) :
    Continuous (actualStationAmbientRead D N) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact continuous_subtype_val

end EMClassification

#print axioms EMClassification.actualStationAmbientRead_val
#print axioms EMClassification.actualStationAmbientRead_continuous
