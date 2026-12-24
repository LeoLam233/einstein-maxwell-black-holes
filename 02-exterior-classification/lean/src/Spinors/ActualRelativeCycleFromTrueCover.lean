import integration_tod3.SpinActualDiscreteOverlapTrivialization
import integration_tod3.SpinActualDualWalkRelativeGeneration
import Mathlib.Topology.LocallyConstant.Basic

/-! Compute the mod-two intersection charge of an interior face
through a genuine locally constant covering over the physical
simply connected three-dimensional core. This replaces a postulated
word-homotopy certificate for each dual walk by actual topology.
The local dual-star cover itself is still supplied by geometry. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem actual_discrete_charge_constant_on_true_connected_patch
    {B C : Type*} [TopologicalSpace B] (U : Set B) (q : B→C)
    (h : ∀ x∈U,q=ᶠ[𝓝 x](fun _=>q x))
    (hp : IsPreconnected U) {x y : B} (hx : x∈U) (hy : y∈U) :
    q x=q y := by
  let _ : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hp
  have L : IsLocallyConstant (fun t : U=>q t) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    exact (h t t.property).comp_tendsto continuous_subtype_val.continuousAt
  exact L.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩

theorem actual_interior_cycle_charge_is_boundary_on_same_core
    {B Tet Face : Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B]
    [SimplyConnectedSpace B] (base : B)
    (A : ActualDiscreteOverlapCharge B (ZMod 2)) (lo hi : Face→Tet) (p : Tet→B)
    (S : Face→B) (pconn : ∀ t,IsPreconnected (A.U (p t)))
    (Sread : ∀ f,S f∈A.U (p (lo f))∩A.U (p (hi f)))
    (z : Face→ZMod 2) (zread : ∀ f,A.edge (p (lo f)) (p (hi f)) (S f)=z f) :
    ∃ t : Tet→ZMod 2,∀ f,z f=t (lo f)+t (hi f) := by
  obtain ⟨q,qloc,qtrans⟩ := A.actual_global_trivialization base
  let t := fun (j : Tet)=>q (p j) (p j)
  have L (j : Tet) (x : B) (hx : x∈A.U (p j)) : q (p j) x=t j :=
    actual_discrete_charge_constant_on_true_connected_patch (A.U (p j)) (q (p j)) (qloc (p j))
      (pconn j) hx (A.mem_U (p j))
  refine ⟨t,fun f=>?_⟩
  have H := qtrans (p (lo f)) (p (hi f)) (S f) (Sread f)
  rw [L _ _ (Sread f).2,L _ _ (Sread f).1,zread f] at H
  rw [H,←add_assoc,ActualDualWalk.zmod_two_add_self,zero_add]

theorem actual_relative_two_cycles_generated_using_true_core_cover
    {B Tet Inner Outer I E : Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B]
    [SimplyConnectedSpace B] [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] (base : B)
    (lo hi : Inner→Tet) (p : Tet→B) (S : Inner→B)
    (comp : Outer→I) (onto : Surjective comp)
    (adj : Outer→Outer→Prop) (conn : ∀ a b,comp a=comp b→Relation.ReflTransGen adj a b)
    (d₃ : (Tet→ZMod 2)→ₗ[ZMod 2](Inner⊕Outer→ZMod 2))
    (d₂ : (Inner⊕Outer→ZMod 2)→ₗ[ZMod 2]E)
    (dd : ∀ t,d₂ (d₃ t)=0)
    (readInner : ∀ t f,d₃ t (.inl f)=t (lo f)+t (hi f))
    (coverage : ∀ z,d₂ z=0→∃ A : ActualDiscreteOverlapCharge B (ZMod 2),
      (∀ t,IsPreconnected (A.U (p t))) ∧
      (∀ f,S f∈A.U (p (lo f))∩A.U (p (hi f))) ∧
      ∀ f,A.edge (p (lo f)) (p (hi f)) (S f)=z (.inl f))
    (boundaryEdge : ∀ z,d₂ z=0→(∀ f,z (.inl f)=0)→
      ∀ a b,adj a b→z (.inr a)+z (.inr b)=0) :
    LinearMap.ker d₂≤
      Submodule.span (ZMod 2) (range (actualSphereFundamentalFaces (Inner:=Inner) comp))⊔LinearMap.range d₃ := by
  classical
  intro z h
  have hz : d₂ z=0 := LinearMap.mem_ker.mp h
  obtain ⟨A,C,F,Z⟩ := coverage z hz
  obtain ⟨t,T⟩ := actual_interior_cycle_charge_is_boundary_on_same_core base A lo hi p S C F
    (fun f=>z (.inl f)) Z
  let w := z-d₃ t
  have W : d₂ w=0 := by rw [show w=z-d₃ t from rfl,map_sub,hz,dd,sub_zero]
  have H (f : Inner) : w (.inl f)=0 := by
    change z (.inl f)-d₃ t (.inl f)=0
    rw [T f,readInner,sub_self]
  obtain ⟨c,Q⟩ := actual_boundary_two_cycle_is_sum_of_connected_surfaces comp onto adj conn w H
    (boundaryEdge w W H)
  have rangeT : d₃ t∈LinearMap.range d₃ := ⟨t,rfl⟩
  have spanW : w∈Submodule.span (ZMod 2) (range (actualSphereFundamentalFaces (Inner:=Inner) comp)) := by
    rw [Q]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  exact Submodule.mem_sup.mpr ⟨w,spanW,d₃ t,rangeT,sub_add_cancel z _⟩

#print axioms actual_discrete_charge_constant_on_true_connected_patch
#print axioms actual_interior_cycle_charge_is_boundary_on_same_core
#print axioms actual_relative_two_cycles_generated_using_true_core_cover
end
end EMClassification.Tod3.SpinObstruction