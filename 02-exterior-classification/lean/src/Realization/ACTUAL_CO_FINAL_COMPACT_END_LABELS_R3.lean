import DOC_ACTUAL_TOPOLOGICAL_END_NESTED_TAILS_R2

/-! A fixed cofinal compact exhaustion can certify the literal
inverse system of all compact complements. All end choices below
are recovered from actual connected components, not from a
separately defined model notion of end. -/
namespace EMClassification.ConverseGlue
open Set Function
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {X:Type*} [TopologicalSpace X]

theorem actual_compact_complement_components_equal_from_common_point
    (K:{K:Set X // IsCompact K}) (a b x:X)
    (A:x∈connectedComponentIn K.valᶜ a) (B:x∈connectedComponentIn K.valᶜ b) :
    connectedComponentIn K.valᶜ a=connectedComponentIn K.valᶜ b := by
  have U (z:X) (H:x∈connectedComponentIn K.valᶜ z) :
      connectedComponentIn K.valᶜ z=connectedComponentIn K.valᶜ x := by
    have T := isPreconnected_connectedComponentIn.subset_connectedComponentIn H
      (connectedComponentIn_subset K.valᶜ z)
    have zK : z∈K.valᶜ := by
      by_contra! H₀
      rw [connectedComponentIn_eq_empty H₀] at H
      exact H
    exact Subset.antisymm T
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (T (mem_connectedComponentIn zK)) (connectedComponentIn_subset K.valᶜ x))
  exact (U a A).trans (U b B).symm

theorem actual_original_TopologicalEnd_eq_of_cofinal_native_sides
    (K:ℕ→{K:Set X // IsCompact K})
    (cofinal:∀V:{K:Set X // IsCompact K},∃n,V.val⊆(K n).val)
    (a b:TopologicalEnd X) (same:∀n,a.side (K n)=b.side (K n)) : a=b := by
  have each (V:{K:Set X // IsCompact K}):a.side V=b.side V := by
    obtain ⟨n,H⟩:=cofinal V
    obtain ⟨x,xK,X⟩:=a.component (K n)
    have xa : x∈a.side (K n) := X.symm ▸ mem_connectedComponentIn xK
    have xb : x∈b.side (K n) := same n ▸ xa
    obtain ⟨u,_,U⟩:=a.component V
    obtain ⟨v,_,W⟩:=b.component V
    rw [U,W]
    exact actual_compact_complement_components_equal_from_common_point V u v x
      (U ▸ a.compatible V (K n) H xa) (W ▸ b.compatible V (K n) H xb)
  have E : a.side=b.side:=funext each
  cases a
  cases b
  cases E
  rfl

theorem actual_original_one_native_nested_component_is_one_topological_end
    (K:ℕ→{K:Set X // IsCompact K})
    (cofinal:∀V:{K:Set X // IsCompact K},∃n,V.val⊆(K n).val)
    (C:ℕ→Set X) (dec:Antitone C)
    (component:∀n,∃x∈(K n).valᶜ,C n=connectedComponentIn (K n).valᶜ x) :
    ∃e:TopologicalEnd X,∀n,e.side (K n)=C n := by
  classical
  have ne (n:ℕ):(C n).Nonempty := by
    obtain ⟨x,xh,h⟩:=component n
    exact ⟨x,h.symm ▸ mem_connectedComponentIn xh⟩
  have co (n:ℕ):IsPreconnected (C n) := by
    obtain ⟨x,_,h⟩:=component n
    rw [h]
    exact isPreconnected_connectedComponentIn
  have cc (n:ℕ):C n⊆(K n).valᶜ := by
    obtain ⟨x,_,h⟩:=component n
    rw [h]
    exact connectedComponentIn_subset _ _
  let m:=fun V:{K:Set X // IsCompact K}=>(cofinal V).choose
  have L (V:{K:Set X // IsCompact K}):C (m V)⊆V.valᶜ :=
    fun z Z H=>cc (m V) Z ((cofinal V).choose_spec H)
  let x:=fun V:{K:Set X // IsCompact K}=>(ne (m V)).choose
  have xm (V:{K:Set X // IsCompact K}):x V∈C (m V):=(ne (m V)).choose_spec
  let S:=fun V:{K:Set X // IsCompact K}=>connectedComponentIn V.valᶜ (x V)
  have LS (V:{K:Set X // IsCompact K}):C (m V)⊆S V:=
    (co (m V)).subset_connectedComponentIn (xm V) (L V)
  have comp (V W:{K:Set X // IsCompact K}) (VW:V.val⊆W.val):S W⊆S V := by
    obtain ⟨z,Z⟩:=ne (max (m V) (m W))
    have zv:z∈S V:=LS V (dec (le_max_left _ _) Z)
    have zw:z∈S W:=LS W (dec (le_max_right _ _) Z)
    have sc : S W⊆V.valᶜ := fun y Y H=>connectedComponentIn_subset W.valᶜ (x W) Y (VW H)
    have T := isPreconnected_connectedComponentIn.subset_connectedComponentIn zw sc
    have E := actual_compact_complement_components_equal_from_common_point V (x V) z z zv
      (mem_connectedComponentIn ((connectedComponentIn_subset _ _) zv))
    change S W⊆connectedComponentIn V.valᶜ (x V)
    rw [E]
    exact T
  let e:TopologicalEnd X:=⟨S,fun V=>⟨x V,L V (xm V),rfl⟩,comp⟩
  refine ⟨e,fun n=>?_⟩
  obtain ⟨z,Z⟩:=ne (max (m (K n)) n)
  obtain ⟨a,_,A⟩:=component n
  have E : e.side (K n)=connectedComponentIn (K n).valᶜ (x (K n)):=rfl
  rw [E,A]
  exact actual_compact_complement_components_equal_from_common_point (K n) _ _ z
    (LS (K n) (dec (le_max_left _ _) Z)) (A ▸ dec (le_max_right _ _) Z)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_compact_complement_components_equal_from_common_point
#print axioms EMClassification.ConverseGlue.actual_original_TopologicalEnd_eq_of_cofinal_native_sides
#print axioms EMClassification.ConverseGlue.actual_original_one_native_nested_component_is_one_topological_end
