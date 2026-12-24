import integration_tod3.SpinActualNativeBoundaryMatrixRowsAreComputedFromTheOriginalFiniteCofacesOnBothSides
import integration_tod3.SpinActualNativeBoundaryAndTetrahedralRowsProduceTheGenuinePreliftCoboundary

namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter SpinClifford
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

def actualSpinEvaluateOriginalEdge {E:Type*} (e:E) : (E→ZMod 2)→ₗ[ZMod 2]ZMod 2 where
  toFun z:=z e
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

variable {C F In Out I E V:Type*} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  [DecidableEq E]

def ActualSpinNativeInnerLinkCofaceList (v:(In⊕Out)→Fin 3→V) (ed:V→V→E) (e:E) {n:ℕ}
    (f:Fin n→In) (last:In):Prop:=
  ∃l:(Fin n⊕Unit)≃actualSpinIncidenceFlags (actualSpinGeometricEdgeOnTriangle v ed) e,
    (∀j,(l (.inl j)).val.1=.inl (f j)) ∧ (l (.inr ())).val.1=.inl last

def ActualSpinNativeOuterEdgeCofaceList (v:(In⊕Out)→Fin 3→V) (ed:V→V→E) (e:E) {n:ℕ}
    (a b:Out) (f:Fin n→In):Prop:=
  ∃l:(Fin 2⊕Fin n)≃actualSpinIncidenceFlags (actualSpinGeometricEdgeOnTriangle v ed) e,
    (l (.inl 0)).val.1=.inr a ∧ (l (.inl 1)).val.1=.inr b ∧ ∀j,(l (.inr j)).val.1=.inl (f j)

omit [DecidableEq In] [DecidableEq Out] in
theorem actual_spin_cyclic_genuine_link_gives_the_authenticated_original_edge_equation
    (v:(In⊕Out)→Fin 3→V) (ed:V→V→E) (e:E) {n:ℕ} (f:Fin n→In) (last:In)
    (source:ActualSpinNativeInnerLinkCofaceList v ed e f last) (z:(In⊕Out)→ZMod 2):
    actualSpinEvaluateOriginalEdge e (actualSpinNativeTriangleBoundary v ed z)=(∑j,z (.inl (f j)))+z (.inl last) := by
  classical
  let a:=actualSpinGeometricEdgeOnTriangle v ed
  let _ : Fintype (actualSpinIncidenceFlags a e):=inferInstanceAs (Fintype {p:(In⊕Out)×Fin 3//a p.1 p.2=e})
  obtain ⟨l,h,h₀⟩:=source
  calc
    _=∑q:actualSpinIncidenceFlags a e,z q.val.1:=actual_spin_the_original_edge_boundary_row_is_the_sum_of_exactly_its_true_incident_triangles v ed e z
    _=∑j:Fin n⊕Unit,z (l j).val.1:=(l.sum_comp (fun p=>z p.val.1)).symm
    _=_:=by rw [Fintype.sum_sum_type];simp [h,h₀]

omit [DecidableEq In] [DecidableEq Out] in
theorem actual_spin_genuine_boundary_edge_and_each_of_its_inner_flags_yield_the_authenticated_original_edge_equation
    (v:(In⊕Out)→Fin 3→V) (ed:V→V→E) (e:E) {n:ℕ} (a b:Out) (f:Fin n→In)
    (source:ActualSpinNativeOuterEdgeCofaceList v ed e a b f) (z:(In⊕Out)→ZMod 2):
    actualSpinEvaluateOriginalEdge e (actualSpinNativeTriangleBoundary v ed z)=z (.inr a)+z (.inr b)+∑j,z (.inl (f j)) := by
  classical
  let g:=actualSpinGeometricEdgeOnTriangle v ed
  let _ : Fintype (actualSpinIncidenceFlags g e):=inferInstanceAs (Fintype {p:(In⊕Out)×Fin 3//g p.1 p.2=e})
  obtain ⟨l,h,h',h₀⟩:=source
  calc
    _=∑q:actualSpinIncidenceFlags g e,z q.val.1:=actual_spin_the_original_edge_boundary_row_is_the_sum_of_exactly_its_true_incident_triangles v ed e z
    _=∑j:Fin 2⊕Fin n,z (l j).val.1:=(l.sum_comp (fun p=>z p.val.1)).symm
    _=_:=by rw [Fintype.sum_sum_type,Fin.sum_univ_two];simp only [h,h',h₀]

variable {B Tet Inner Outer E' :Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B] [SimplyConnectedSpace B]
  [Fintype Tet] [DecidableEq Tet] [Fintype Inner] [DecidableEq Inner] [Fintype Outer] [DecidableEq Outer] [Fintype I] [DecidableEq I] [DecidableEq E']

theorem actual_spin_regular_marked_topological_core_has_native_relative_generation_and_correction_with_no_algebraic_boundary_contracts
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
    (vertex:Tet→Fin 4→V) (facet:Tet→Fin 4→Inner⊕Outer) (tri:(Inner⊕Outer)→Fin 3→V) (ed:V→V→E')
    (ordered:∀t j,tri (facet t j)=actualSpinTetrahedronFaceVertices (vertex t) j)
    (two:∀f:Inner,∃e:Fin 2≃actualSpinIncidenceFlags facet (.inl f),(e 0).val.1=lo f ∧ (e 1).val.1=hi f)
    (inner:∀i j f,((book i).fan j).wrap=some f→∃e:E',ActualSpinNativeInnerLinkCofaceList tri ed e
      (fun a=>(((book i).fan j).e a).val) f.val)
    (outer:∀a b,adj a b→∃(e:E') (n:ℕ) (ins:Fin n→Inner),ActualSpinNativeOuterEdgeCofaceList tri ed e a b ins) :
    let d₂:=actualSpinNativeTriangleBoundary tri ed
    let d₃:=actualSpinNativeTetrahedralBoundary facet
    (LinearMap.ker d₂≤Submodule.span (ZMod 2) (range (actualSphereFundamentalFaces (Inner:=Inner) comp))⊔LinearMap.range d₃) ∧
      ∀φ:(Inner⊕Outer→ZMod 2)→ₗ[ZMod 2]ZMod 2,(∀t,φ (d₃ t)=0)→(∀i,φ (actualSphereFundamentalFaces comp i)=0)→
        ∃β:(E'→ZMod 2)→ₗ[ZMod 2]ZMod 2,β.comp d₂=φ := by
  intro d₂ d₃
  apply actual_spin_original_physical_core_link_rows_produce_relative_generation_and_global_correction
    base K closed cover lo hi con U op inside p face join shared onFace L book comp onto adj conn d₃ d₂
    (actual_spin_four_native_faces_force_boundary_squared_zero_on_the_full_marked_chain vertex facet tri ed ordered)
  · intro z f
    obtain ⟨l,left,right⟩:=two f
    exact actual_spin_the_two_native_tetrahedra_on_an_inner_face_give_its_full_boundary_row facet (.inl f) (lo f) (hi f) l left right z
  · intro i j f wrap
    obtain ⟨e,flags⟩:=inner i j f wrap
    exact ⟨actualSpinEvaluateOriginalEdge e,actual_spin_cyclic_genuine_link_gives_the_authenticated_original_edge_equation tri ed e _ _ flags⟩
  · intro a b hab
    obtain ⟨e,n,ins,flags⟩:=outer a b hab
    exact ⟨actualSpinEvaluateOriginalEdge e,n,ins,actual_spin_genuine_boundary_edge_and_each_of_its_inner_flags_yield_the_authenticated_original_edge_equation tri ed e a b ins flags⟩

#print axioms actual_spin_cyclic_genuine_link_gives_the_authenticated_original_edge_equation
#print axioms actual_spin_genuine_boundary_edge_and_each_of_its_inner_flags_yield_the_authenticated_original_edge_equation
#print axioms actual_spin_regular_marked_topological_core_has_native_relative_generation_and_correction_with_no_algebraic_boundary_contracts
end
end EMClassification.Tod3.SpinObstruction