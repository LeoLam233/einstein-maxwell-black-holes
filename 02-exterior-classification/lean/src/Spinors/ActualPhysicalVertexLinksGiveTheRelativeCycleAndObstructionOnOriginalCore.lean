import integration_tod3.SpinActualSimplyConnectedVertexLinkIntegratesTrueEdgeFanSigns
import integration_tod3.SpinActualObstructionCoboundaryPoly

/-! A concrete cellular route to the relative obstruction on a physically
triangulated compact core. Its edge rows alone force cyclic parity on
the actual vertex links. Global core side labels, relative generation,
and hence a mod-two spin correction are outputs, not parameters. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000

def actualSpinPhysicalActiveFaces {B Tet F:Type*} (U:Set B) (K:Tet→Set B) (lo hi:F→Tet) : Set F :=
  {f|∃x,x∈U ∧ x∈K (lo f) ∧ x∈K (hi f)}

structure ActualSpinPhysicalLinkData (L Tet F:Type*) [TopologicalSpace L] (lo hi:F→Tet) where
  base:L
  K:Tet→Set L
  closed:∀t,IsClosed (K t)
  cover:∀x,∃t,x∈K t
  connected:∀x a b,x∈K a→x∈K b→Relation.ReflTransGen (actualSpinIncidentTetStep K lo hi x) a b
  U:L→Set L
  op:∀l,IsOpen (U l)
  inside:∀l,l∈U l
  tetPoint:Tet→L
  facePoint:F→L
  joined:∀t,IsPreconnected (U (tetPoint t))
  shared:∀f,facePoint f∈U (tetPoint (lo f))∩U (tetPoint (hi f))
  onFace:∀f,facePoint f∈K (lo f)∩K (hi f)
  fan:∀l,ActualSpinPhysicalFan lo hi (actualSpinPhysicalActiveFaces (U l) K lo hi)

variable {B Tet Inner Outer I E:Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B] [SimplyConnectedSpace B]
  [Fintype Tet] [Fintype I] [DecidableEq I] [AddCommGroup E] [Module (ZMod 2) E]

theorem actual_spin_original_physical_core_link_rows_produce_relative_generation_and_global_correction
    (base:B) (K:Tet→Set B) (closed:∀t,IsClosed (K t)) (cover:∀x,∃t,x∈K t)
    (lo hi:Inner→Tet) (con:∀x a b,x∈K a→x∈K b→Relation.ReflTransGen (actualSpinIncidentTetStep K lo hi x) a b)
    (U:B→Set B) (op:∀i,IsOpen (U i)) (inside:∀i,i∈U i)
    (p:Tet→B) (face:Inner→B) (join:∀t,IsPreconnected (U (p t)))
    (shared:∀f,face f∈U (p (lo f))∩U (p (hi f))) (onFace:∀f,face f∈K (lo f)∩K (hi f))
    (L:B→Type*) [∀i,TopologicalSpace (L i)] [∀i,LocallyPathConnectedSpace (L i)] [∀i,SimplyConnectedSpace (L i)]
    (book:∀i,ActualSpinPhysicalLinkData (L i) Tet (actualSpinPhysicalActiveFaces (U i) K lo hi)
      (fun f=>lo f.val) (fun f=>hi f.val))
    (comp:Outer→I) (onto:Surjective comp) (adj:Outer→Outer→Prop)
    (conn:∀a b,comp a=comp b→Relation.ReflTransGen adj a b)
    (d₃:(Tet→ZMod 2)→ₗ[ZMod 2](Inner⊕Outer→ZMod 2)) (d₂:(Inner⊕Outer→ZMod 2)→ₗ[ZMod 2]E)
    (dd:∀t,d₂ (d₃ t)=0) (faceRow:∀t f,d₃ t (.inl f)=t (lo f)+t (hi f))
    (innerEdge:∀i j f,((book i).fan j).wrap=some f→∃d:E→ₗ[ZMod 2]ZMod 2,∀z,d (d₂ z)=
      (∑a:Fin ((book i).fan j).n,z (.inl (((book i).fan j).e a).val))+z (.inl f.val))
    (outerEdge:∀a b,adj a b→∃(d:E→ₗ[ZMod 2]ZMod 2) (n:ℕ) (insideEdge:Fin n→Inner),
      ∀z,d (d₂ z)=z (.inr a)+z (.inr b)+∑j,z (.inl (insideEdge j))) :
    (LinearMap.ker d₂≤Submodule.span (ZMod 2) (range (actualSphereFundamentalFaces (Inner:=Inner) comp))⊔LinearMap.range d₃) ∧
    ∀φ:(Inner⊕Outer→ZMod 2)→ₗ[ZMod 2]ZMod 2,(∀t,φ (d₃ t)=0)→(∀i,φ (actualSphereFundamentalFaces comp i)=0)→
      ∃β:E→ₗ[ZMod 2]ZMod 2,β.comp d₂=φ := by
  classical
  have generation:LinearMap.ker d₂≤Submodule.span (ZMod 2) (range (actualSphereFundamentalFaces (Inner:=Inner) comp))⊔LinearMap.range d₃ := by
    intro z hz
    have h:d₂ z=0:=LinearMap.mem_ker.mp hz
    have localSides (i:B) : ∃q:Tet→ZMod 2,∀f x,x∈U i→x∈K (lo f)→x∈K (hi f)→q (lo f)+q (hi f)=z (.inl f) := by
      let V:=book i
      obtain ⟨q,eq⟩:=actual_spin_vertex_link_side_labels_from_its_genuine_linear_and_circular_edge_fans V.base V.K V.closed V.cover
        (fun f=>lo f.val) (fun f=>hi f.val) V.connected V.U V.op V.inside V.tetPoint V.facePoint V.joined V.shared V.onFace V.fan
        (fun f=>z (.inl f.val)) (fun j f hf=>by
          obtain ⟨d,dr⟩:=innerEdge i j f hf
          have r:=dr z
          rw [h,map_zero] at r
          exact r.symm)
      exact ⟨q,fun f x hx hl hr=>eq ⟨f,x,hx,hl,hr⟩⟩
    obtain ⟨t,side⟩:=actual_spin_physical_cell_side_system_integrates_on_simply_connected_space base K closed cover lo hi con
      U op inside p face join shared onFace (fun f=>z (.inl f)) localSides
    let w:=z-d₃ t
    have W:d₂ w=0:=by change d₂ (z-d₃ t)=0;rw [map_sub,h,dd,sub_zero]
    have zero (f:Inner) : w (.inl f)=0:=by change z (.inl f)-d₃ t (.inl f)=0;rw [faceRow,side,sub_self]
    have outer (a b:Outer) (hab:adj a b) : w (.inr a)+w (.inr b)=0 := by
      obtain ⟨d,n,ins,R⟩:=outerEdge a b hab
      have row:=R w
      rw [W,map_zero] at row
      simpa only [zero,Finset.sum_const_zero,add_zero] using row.symm
    obtain ⟨c,rep⟩:=actual_boundary_two_cycle_is_sum_of_connected_surfaces comp onto adj conn w zero outer
    have sph:w∈Submodule.span (ZMod 2) (range (actualSphereFundamentalFaces (Inner:=Inner) comp)) := by
      rw [rep];apply Submodule.sum_mem
      intro i _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
    exact Submodule.mem_sup.mpr ⟨w,sph,d₃ t,⟨t,rfl⟩,sub_add_cancel z _⟩
  exact ⟨generation,fun φ closedφ spheres=>SpinObstructionPoly.genuine_mod_two_cocycle_coboundary_from_boundary_generators
    d₃ d₂ (actualSphereFundamentalFaces comp) φ generation closedφ spheres⟩

#print axioms actual_spin_original_physical_core_link_rows_produce_relative_generation_and_global_correction
end
end EMClassification.Tod3.SpinObstruction
