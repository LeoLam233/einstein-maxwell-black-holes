import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Connected.Clopen

/-! C30R L5292–5299. Properness away from the actual end values,
local coordinate inverses, and one true far fibre suffice for
global multiplicity one. A fibre homeomorphism is built over every
point, including the potentially empty fibres. -/
namespace EMClassification.Tod3.Recovery

open Set

noncomputable section

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space E]

theorem proper_actual_fiber_evenly_covered {f : E→X}
    (pr : IsProperMap f) (loc : IsLocalHomeomorph f) (x : X) :
    IsEvenlyCovered f x (f ⁻¹' {x}) := by
  have H (e : E) (_ : e∈f ⁻¹' {x}) :
      ∃ F : OpenPartialHomeomorph E X, e∈F.source ∧ F=f := by
    obtain ⟨F,h,e⟩ := loc e
    exact ⟨F,h,e.symm⟩
  have finite : (f ⁻¹' {x}).Finite :=
    (pr.isCompact_preimage isCompact_singleton).finite
      (IsDiscrete.of_openPartialHomeomorph f subset_rfl H)
  exact pr.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph finite H

def oneActualFibre (f : E→X) (x : X) : Prop :=
  Nonempty (f ⁻¹' {x}) ∧ Subsingleton (f ⁻¹' {x})

omit [TopologicalSpace X] [T2Space E] in
theorem transported_actual_fibre_property {f : E→X} {x y : X}
    (F : (f ⁻¹' {x}) ≃ₜ (f ⁻¹' {y})) :
    oneActualFibre f x ↔ oneActualFibre f y := by
  constructor
  · rintro ⟨⟨a⟩,h⟩
    exact ⟨⟨F a⟩,⟨fun v w=>F.symm.injective (h.elim _ _)⟩⟩
  · rintro ⟨⟨a⟩,h⟩
    exact ⟨⟨F.symm a⟩,⟨fun v w=>F.injective (h.elim _ _)⟩⟩

theorem actual_fibre_count_one_clopen {f : E→X}
    (pr : IsProperMap f) (loc : IsLocalHomeomorph f) :
    IsClopen {x | oneActualFibre f x} := by
  have locally (x : X) : ∃ U : Set X,x∈U ∧ IsOpen U ∧
      ∀ y∈U, oneActualFibre f y ↔ oneActualFibre f x := by
    obtain ⟨di,U,xU,oU,oF,F,hF⟩ := proper_actual_fiber_evenly_covered pr loc x
    refine ⟨U,xU,oU,?_⟩
    intro y yU
    have same : IsEvenlyCovered f y (f ⁻¹' {x}) := ⟨di,U,yU,oU,oF,F,hF⟩
    exact (transported_actual_fibre_property same.fiberHomeomorph).symm
  constructor
  · apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro x xN
    obtain ⟨U,xU,oU,eq⟩ := locally x
    exact Filter.mem_of_superset (oU.mem_nhds xU) fun y yU h=>xN ((eq y yU).mp h)
  · rw [isOpen_iff_mem_nhds]
    intro x xP
    obtain ⟨U,xU,oU,eq⟩ := locally x
    exact Filter.mem_of_superset (oU.mem_nhds xU) fun y yU=>(eq y yU).mpr xP

theorem actual_developing_map_bijective {f : E→X} [PreconnectedSpace X]
    (pr : IsProperMap f) (loc : IsLocalHomeomorph f) {x₀ : X} (seed : oneActualFibre f x₀) :
    Function.Bijective f := by
  have C := actual_fibre_count_one_clopen pr loc
  have u : {x|oneActualFibre f x}=univ := C.eq_univ ⟨x₀,seed⟩
  have allFibre (x : X) : oneActualFibre f x := by
    change x∈{x|oneActualFibre f x}
    rw [u]
    trivial
  constructor
  · intro a b e
    let A : f ⁻¹' {f a} := ⟨a,rfl⟩
    let B : f ⁻¹' {f a} := ⟨b,e.symm⟩
    exact congrArg Subtype.val ((allFibre (f a)).2.elim A B)
  · intro x
    obtain ⟨⟨e,he⟩⟩ := (allFibre x).1
    exact ⟨e,he⟩

#print axioms proper_actual_fiber_evenly_covered
#print axioms actual_fibre_count_one_clopen
#print axioms actual_developing_map_bijective

end
end EMClassification.Tod3.Recovery
