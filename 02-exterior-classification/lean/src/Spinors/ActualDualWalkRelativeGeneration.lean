import integration_tod3.SpinActualDualWalkBoundary

/-! Chain realization of the small relative-duality step of C30R.
Once the actual triangulated truncated three-manifold provides
its dual walks, elementary loops and boundary adjacency, a closed
mod-two 2-chain is an actual tetrahedral boundary plus a sum of
its connected boundary surfaces. No H₂ generation statement is
assumed. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function
noncomputable section

def actualSphereFundamentalFaces {Inner Outer I : Type*} [DecidableEq I]
    (comp : Outer→I) (i : I) : Inner⊕Outer→ZMod 2 :=
  fun f => match f with
    | .inl _ => 0
    | .inr f => if i=comp f then 1 else 0

theorem actual_mod_two_adjacent_boundary_labels_match {Outer : Type*}
    (w : Outer→ZMod 2) (adj : Outer→Outer→Prop)
    (atEdge : ∀ a b,adj a b→w a+w b=0)
    {a b : Outer} (path : Relation.ReflTransGen adj a b) : w a=w b := by
  induction path with
  | refl => rfl
  | @tail b c p edge ih =>
    have H := atEdge b c edge
    rw [ih]
    calc
      w b=w b+(w c+w c) := by rw [ActualDualWalk.zmod_two_add_self,add_zero]
      _=(w b+w c)+w c := (add_assoc _ _ _).symm
      _=w c := by rw [H,zero_add]

theorem actual_boundary_two_cycle_is_sum_of_connected_surfaces
    {Inner Outer I : Type*} [Fintype I] [DecidableEq I]
    (comp : Outer→I) (onto : Surjective comp)
    (adj : Outer→Outer→Prop)
    (conn : ∀ a b,comp a=comp b→Relation.ReflTransGen adj a b)
    (z : Inner⊕Outer→ZMod 2)
    (insideZero : ∀ f,z (.inl f)=0)
    (boundaryCycle : ∀ a b,adj a b→z (.inr a)+z (.inr b)=0) :
    ∃ c : I→ZMod 2,z=∑ i : I,c i • actualSphereFundamentalFaces (Inner:=Inner) comp i := by
  classical
  let r := fun i=>Classical.choose (onto i)
  have rc (i : I) : comp (r i)=i := Classical.choose_spec (onto i)
  let c := fun i=>z (.inr (r i))
  refine ⟨c,?_⟩
  funext f
  cases f with
  | inl f => simp [actualSphereFundamentalFaces,insideZero]
  | inr f =>
    have h : z (.inr (r (comp f)))=z (.inr f) :=
      actual_mod_two_adjacent_boundary_labels_match (fun f=>z (.inr f)) adj boundaryCycle
        (conn _ _ (rc _))
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,actualSphereFundamentalFaces,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq']
    simpa only [Finset.mem_univ,ite_true] using h.symm

theorem actual_relative_two_cycle_generation_from_dual_geometry
    {Tet Inner Outer Edge I E : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E]
    (lo hi : Inner→Tet) (b : Edge→Tet)
    (rel : ∀ e,ActualDualWalk lo hi (b e) (b e))
    (root : Tet) (paths : ∀ t,ActualDualWalk lo hi root t)
    (samePaths : ∀ t (p q : ActualDualWalk lo hi root t),ActualDualWalk.WithRelations b rel p q)
    (comp : Outer→I) (onto : Surjective comp)
    (adj : Outer→Outer→Prop) (conn : ∀ a b,comp a=comp b→Relation.ReflTransGen adj a b)
    (d₃ : (Tet→ZMod 2)→ₗ[ZMod 2](Inner⊕Outer→ZMod 2))
    (d₂ : (Inner⊕Outer→ZMod 2)→ₗ[ZMod 2]E)
    (dd : ∀ t,d₂ (d₃ t)=0)
    (readInner : ∀ t f,d₃ t (.inl f)=t (lo f)+t (hi f))
    (aroundEdge : ∀ z,d₂ z=0→∀ e,(rel e).charge (fun f=>z (.inl f))=0)
    (boundaryEdge : ∀ z,d₂ z=0→(∀ f,z (.inl f)=0)→
      ∀ a b,adj a b→z (.inr a)+z (.inr b)=0) :
    LinearMap.ker d₂≤
      Submodule.span (ZMod 2) (range (actualSphereFundamentalFaces (Inner:=Inner) comp))⊔LinearMap.range d₃ := by
  classical
  intro z h
  have hz : d₂ z=0 := LinearMap.mem_ker.mp h
  obtain ⟨t,T⟩ := ActualDualWalk.interior_two_cycle_is_dual_tetrahedron_boundary b rel root paths samePaths
    (fun f=>z (.inl f)) (aroundEdge z hz)
  let w := z-d₃ t
  have W : d₂ w=0 := by rw [show w=z-d₃ t from rfl,map_sub,hz,dd,sub_zero]
  have H (f : Inner) : w (.inl f)=0 := by
    change z (.inl f)-d₃ t (.inl f)=0
    rw [T f,readInner,sub_self]
  obtain ⟨c,C⟩ := actual_boundary_two_cycle_is_sum_of_connected_surfaces comp onto adj conn w H
    (boundaryEdge w W H)
  have rangeT : d₃ t∈LinearMap.range d₃ := ⟨t,rfl⟩
  have spanW : w∈Submodule.span (ZMod 2) (range (actualSphereFundamentalFaces (Inner:=Inner) comp)) := by
    rw [C]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  apply Submodule.mem_sup.mpr
  exact ⟨w,spanW,d₃ t,rangeT,sub_add_cancel z _⟩

#print axioms actual_mod_two_adjacent_boundary_labels_match
#print axioms actual_boundary_two_cycle_is_sum_of_connected_surfaces
#print axioms actual_relative_two_cycle_generation_from_dual_geometry
end
end EMClassification.Tod3.SpinObstruction

