import integration_tod3.SpinActualTheGenuinePolarSphereTailAloneErasesTheMeasuredBoundaryObstructionOfTheOriginalClippedCore

namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter SpinClifford PairedGeometry Tod4 MeasureTheory
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4900000

structure ActualSpinPhysicalAngularMarkedEndData
    {J B X:Type*} [Fintype J] [DecidableEq J] [TopologicalSpace B] [TopologicalSpace X]
    (r:ContinuousMap X B) (K:Set (Finset J)) (e:B≃ₜactualSpinBarycentricUnderlying K)
    (A:ActualSpatialMetricAtlas X) {F:Type*} (tri:F→Fin 3→J) (E:Type*) where
  V:TopologicalSpace.Opens X
  lower:ℝ
  cylinder:V≃ₜActualEndUnitSphere×Ioi lower
  L:Set (Finset J)
  angular:ActualEndUnitSphere≃ₜactualSpinBarycentricUnderlying L
  clipped:∀v:V,(e (r v.val)).val=(angular (cylinder v).1).val
  coordinate:OpenPartialHomeomorph X SpaceModel
  source:coordinate.source=(V:Set X)
  nativeAngular:∀v:V,coordinate v.val=((cylinder v).2.val-lower) • (cylinder v).1.val
  forward:∀p,ContDiffOn ℝ ∞ (actualSpinAnnularForward coordinate (A.chart p)) (actualSpinAnnularChartOverlap coordinate (A.chart p))
  backward:∀p,ContDiffOn ℝ ∞ (actualSpinAnnularForward (A.chart p) coordinate) (actualSpinAnnularChartOverlap (A.chart p) coordinate)
  edge:F→Fin 3→E
  pair:E→Fin 2→J
  order:∀f i,pair (edge f i)=actualSpinOrientedTriangleEdges (tri f) i
  cofaces:(F×Fin 3)≃(E×Fin 2)
  coface:∀x,(cofaces x).1=edge x.1 x.2
  triangle:∀f,∃s∈L,Finset.univ.image (tri f)⊆s

variable {B Tet Inner Outer I Edge J M:Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B] [SimplyConnectedSpace B] [TopologicalSpace M]
  [Fintype Tet] [DecidableEq Tet] [Fintype Inner] [DecidableEq Inner] [Fintype Outer] [DecidableEq Outer]
  [Fintype I] [DecidableEq I] [DecidableEq Edge] [Fintype J] [LinearOrder J] [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]

theorem actual_spin_the_genuine_core_and_its_geometrically_marked_sphere_tails_build_the_whole_true_spin_bundle_without_prescribed_angular_frames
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
    (vertex:Tet→Fin 4→J) (facet:Tet→Fin 4→Inner⊕Outer) (tri:(Inner⊕Outer)→Fin 3→J) (ed:J→J→Edge)
    (ordered:∀t j,tri (facet t j)=actualSpinTetrahedronFaceVertices (vertex t) j)
    (two:∀f:Inner,∃e:Fin 2≃actualSpinIncidenceFlags facet (.inl f),(e 0).val.1=lo f ∧ (e 1).val.1=hi f)
    (inner:∀i j f,((book i).fan j).wrap=some f→∃e:Edge,ActualSpinNativeInnerLinkCofaceList tri ed e
      (fun a=>(((book i).fan j).e a).val) f.val)
    (outer:∀a b,adj a b→∃(e:Edge) (n:ℕ) (ins:Fin n→Inner),ActualSpinNativeOuterEdgeCofaceList tri ed e a b ins)
    (r:ContinuousMap M B) (ι:ContinuousMap B M) (right:∀y,r (ι y)=y)
    (H:(ContinuousMap.id M).Homotopy (ι.comp r)) (fixed:∀t x,r (H (t,x))=r x)
    (K₀:Set (Finset J)) (e:B≃ₜactualSpinBarycentricUnderlying K₀) (A:ActualSpatialMetricAtlas M)
    (P:ActualC30RMarkedSpinPrelift A) (smooth:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (owner:J→M) (mark:∀j,(A.chart (owner j)).source=r ⁻¹' actualSpinPhysicalOpenStar K₀ e {j})
    (sel:M→J) (selected:∀x,x∈(A.chart (owner (sel x))).source)
    (tb:∀t,∃a∈K₀,Finset.univ.image (vertex t)⊆a) (fb:∀f,∃a∈K₀,Finset.univ.image (tri f)⊆a)
    (triangles:∀a:ActualSpinPhysicalNerveTriangle K₀,∃f:Inner⊕Outer,tri f=actualSpinNerveFaceVertices a)
    (lab:M→J) (chart:∀v,(A.chart v).source=r ⁻¹' actualSpinPhysicalOpenStar K₀ e {lab v})
    (BE:I→Type*) [∀i,Fintype (BE i)]
    (spheres:∀i,Nonempty (ActualSpinPhysicalAngularMarkedEndData r K₀ e A (fun f:{f:Outer//i=comp f}=>tri (.inr f.val)) (BE i))) :
    let G₀:=A.actualSelectPhysicalCover owner sel selected
    ∃(G:ActualC30RMarkedSpinLift G₀) (b:J→J→ZMod 2),G₀.volume=A.volume ∧
      (∀x,G.coframe x=P.coframe (owner (sel x))) ∧
      ∀x y v,G.lift x y v=actualSpinLiftSign (b (sel x) (sel y)) (P.lift (owner (sel x)) (owner (sel y)) v) := by
  classical
  intro G₀
  let point:=fun f=>ι (e.symm (actualSpinNativeBarycenterOnItsOriginalSimplex K₀ (Finset.univ.image (tri f))
    (Finset.univ_nonempty.image _) (fb f)))
  let label:=fun f=>owner ∘ tri f
  let charge:=fun f=>P.defect (label f 0) (label f 1) (label f 2) (point f)
  let d₂:=actualSpinNativeTriangleBoundary tri ed
  let d₃:=actualSpinNativeTetrahedralBoundary facet
  have native:∀z,actualSpinFaceChargeLinear charge (d₃ z)=0:=actual_spin_every_native_tetrahedral_chain_has_zero_true_quaternion_face_charge_from_its_geometric_marking
    r ι right H fixed K₀ e P smooth owner mark vertex facet tri ordered tb fb
  have boundary (i:I):actualSpinFaceChargeLinear charge (actualSphereFundamentalFaces (Inner:=Inner) comp i)=0:=by
    rw [actual_spin_face_charge_on_one_physical_boundary_component]
    obtain ⟨C⟩:=spheres i
    exact actual_spin_the_spherical_end_gives_zero_native_boundary_charge_from_its_true_angular_marking_at_a_single_height r ι right H fixed K₀ e P smooth owner mark lab chart C.V C.lower C.cylinder C.L C.angular C.clipped C.coordinate C.source C.forward C.backward _ C.edge C.pair C.order C.cofaces C.coface (fun f=>fb (.inr f.val)) C.triangle
  obtain ⟨_,correction⟩:=actual_spin_regular_marked_topological_core_has_native_relative_generation_and_correction_with_no_algebraic_boundary_contracts
    base K closed cover lo hi con U op inside p face join shared onFace L book comp onto adj conn vertex facet tri ed ordered two inner outer
  have primitive:=correction (actualSpinFaceChargeLinear charge) native boundary
  obtain ⟨one,pair,all⟩:=actual_spin_the_same_native_compact_simplex_account_identifies_every_physical_triple_without_any_extra_path_or_edge_read
    r ι right H fixed K₀ e A owner mark tri ed fb triangles
  exact actual_spin_the_original_cellular_primitive_produces_a_true_global_same_volume_marked_spin_structure P owner sel selected smooth one pair label point ed d₂ all primitive

#print axioms actual_spin_the_genuine_core_and_its_geometrically_marked_sphere_tails_build_the_whole_true_spin_bundle_without_prescribed_angular_frames
end
end EMClassification.Tod3.SpinObstruction
