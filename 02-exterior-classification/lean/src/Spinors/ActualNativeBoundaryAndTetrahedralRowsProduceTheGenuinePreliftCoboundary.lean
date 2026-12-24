import integration_tod3.SpinActualOneGenuineSphereCollarChartCancelsAllBoundaryObstructionFaces

namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function SpinClifford PairedGeometry Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

theorem actual_spin_face_charge_on_one_physical_boundary_component
    {Inner Outer I:Type*} [Fintype Inner] [Fintype Outer] [DecidableEq I] (comp:Outer→I) (i:I) (w:Inner⊕Outer→ZMod 2) :
    actualSpinFaceChargeLinear w (actualSphereFundamentalFaces comp i)=∑j:{f:Outer//i=comp f},w (.inr j.val) := by
  classical
  change (∑f:Inner⊕Outer,actualSphereFundamentalFaces comp i f*w f)=_
  rw [Fintype.sum_sum_type]
  simp only [actualSphereFundamentalFaces,zero_mul,Finset.sum_const_zero,zero_add,ite_mul,one_mul]
  rw [←Finset.sum_filter]
  rw [←Finset.sum_subtype_eq_sum_filter]
  simp

structure ActualSpinClosedBoundaryChart {M F:Type*} [TopologicalSpace M] (A:ActualSpatialMetricAtlas M)
    (E:Type*) (tri:F→Fin 3→M) (point:F→M) where
  anchor:M
  edge:F→Fin 3→E
  pair:E→Fin 2→M
  edgePoint:E→M
  cell:F→Fin 3→Set M
  ordered:∀f i,pair (edge f i)=actualSpinOrientedTriangleEdges (tri f) i
  connected:∀f i,IsPreconnected (cell f i)
  shared:∀f i,point f∈cell f i ∧ edgePoint (edge f i)∈cell f i
  chart:∀f i x,x∈cell f i→x∈(A.chart anchor).source ∧
    x∈(A.chart (pair (edge f i) 0)).source ∧ x∈(A.chart (pair (edge f i) 1)).source
  twice:(F×Fin 3)≃(E×Fin 2)
  mark:∀x,(twice x).1=edge x.1 x.2

variable {B Tet Inner Outer I E M:Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B] [SimplyConnectedSpace B] [TopologicalSpace M]
  [Fintype Tet] [DecidableEq Tet] [Fintype Inner] [DecidableEq Inner] [Fintype Outer] [DecidableEq Outer]
  [Fintype I] [DecidableEq I] [AddCommGroup E] [Module (ZMod 2) E]

theorem actual_spin_physical_regular_core_and_marked_spherical_collars_determine_its_true_coboundary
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
      ∀z,d (d₂ z)=z (.inr a)+z (.inr b)+∑j,z (.inl (insideEdge j)))
    {A:ActualSpatialMetricAtlas M} (P:ActualC30RMarkedSpinPrelift A)
    (smooth:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (ι:B→M) (vertex:Tet→Fin 4→M) (facet:Tet→Fin 4→Inner⊕Outer) (tri:(Inner⊕Outer)→Fin 3→M) (boundaryPoint:Outer→B)
    (cell:Tet→Fin 4→Set M)
    (ordered:∀t j,tri (facet t j)=actualSpinTetrahedronFaceVertices (vertex t) j)
    (connected:∀t j,IsPreconnected (cell t j))
    (ends:∀t j,ι (Sum.elim face boundaryPoint (facet t j))∈cell t j ∧ ι (p t)∈cell t j)
    (covers:∀t j x,x∈cell t j→∀a,x∈(A.chart (tri (facet t j) a)).source)
    (inc:∀t,d₃ (Pi.single t 1)=∑j:Fin 4,Pi.single (facet t j) 1)
    (BE:I→Type*) [∀i,Fintype (BE i)]
    (collars:∀i,ActualSpinClosedBoundaryChart A (BE i) (fun f:{f:Outer//i=comp f}=>tri (.inr f.val))
      (fun f=>ι (boundaryPoint f.val))) :
    let point:=fun f=>ι (Sum.elim face boundaryPoint f)
    let charge:=fun f=>P.defect (tri f 0) (tri f 1) (tri f 2) (point f)
    ∃c:E→ₗ[ZMod 2]ZMod 2,c.comp d₂=actualSpinFaceChargeLinear charge := by
  intro point charge
  obtain ⟨_,correction⟩:=actual_spin_original_physical_core_link_rows_produce_relative_generation_and_global_correction
    base K closed cover lo hi con U op inside p face join shared onFace L book comp onto adj conn d₃ d₂ dd faceRow innerEdge outerEdge
  apply correction
  · exact actual_spin_coboundary_of_the_true_quaternion_obstruction_vanishes_on_all_tetrahedral_chains P smooth vertex facet tri point
      (fun t=>ι (p t)) cell ordered connected ends covers d₃ inc
  · intro i
    rw [actual_spin_face_charge_on_one_physical_boundary_component]
    let c:=collars i
    exact actual_spin_physically_framed_collar_makes_the_native_face_obstruction_sum_zero P smooth c.anchor
      (fun f:{f:Outer//i=comp f}=>tri (.inr f.val)) (fun f=>ι (boundaryPoint f.val)) c.edge c.pair c.edgePoint c.cell
      c.ordered c.connected c.shared c.chart c.twice c.mark

#print axioms actual_spin_face_charge_on_one_physical_boundary_component
#print axioms actual_spin_physical_regular_core_and_marked_spherical_collars_determine_its_true_coboundary
end
end EMClassification.Tod3.SpinObstruction