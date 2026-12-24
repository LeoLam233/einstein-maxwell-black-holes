import integration_tod3.SpinActualGenuineMarkedOriginalCoreWithPhysicalSphericalAngularTailsCreatesTheWholeSpinBundleWithoutAnyBoundaryCocycleData
import integration_tod3.SpinActualOriginalCollarCutAndCompactCoreMarkingSupplyTheMeasuredGlobalPhysicalPrelift

namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter SpinClifford PairedGeometry Tod4 MeasureTheory RestHarmonic
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000

theorem actual_spin_the_written_pair_domains_of_an_entire_original_collared_core_are_simply_connected_without_an_angular_covering_assumption
    {Y B J:Type*} [TopologicalSpace Y] [TopologicalSpace B] [Fintype J] [DecidableEq J]
    (r:ContinuousMap Y B) (inc:ContinuousMap B Y) (right:∀b,r (inc b)=b)
    (H:(ContinuousMap.id Y).Homotopy (inc.comp r)) (fixed:∀t v,r (H (t,v))=r v)
    (K:Set (Finset J)) (e:B≃ₜactualSpinBarycentricUnderlying K) (A:ActualSpatialMetricAtlas Y)
    (lab:Y→J) (mark:∀p,(A.chart p).source=r ⁻¹' actualSpinPhysicalOpenStar K e {lab p})
    (p q:Y) (h:Nonempty (A.spinOverlap p q)):SimplyConnectedSpace (A.spinOverlap p q) := by
  let T:=actualSpinWrittenMetricOverlapIsTheActualPhysicalOpenIntersection A p q
  let t:Finset J:={lab p,lab q}
  let V:=r ⁻¹' actualSpinPhysicalOpenStar K e t
  have eq:(A.chart p).source∩(A.chart q).source=V:=by rw [mark,mark];ext x;simp [V,t,actualSpinPhysicalOpenStar]
  obtain ⟨x⟩:=h
  have ne:V.Nonempty:=⟨(T x).val,eq ▸ (T x).property⟩
  obtain ⟨_,ct,_,_⟩:=actual_spin_marked_barycentric_stars_stay_genuine_good_domains_on_the_full_noncompact_collared_exterior r inc right H fixed K e t (Finset.insert_nonempty ..) ne
  let _ : ContractibleSpace ↥((A.chart p).source∩(A.chart q).source:Set Y):=eq.symm ▸ ct
  let _ : ContractibleSpace (A.spinOverlap p q):=T.contractibleSpace
  infer_instance

variable {B Tet Inner Outer I Edge J M S:Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B] [SimplyConnectedSpace B]
  [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [Fintype Tet] [DecidableEq Tet] [Fintype Inner] [DecidableEq Inner] [Fintype Outer] [DecidableEq Outer]
  [Fintype I] [DecidableEq I] [DecidableEq Edge] [Fintype J] [LinearOrder J]

theorem actual_spin_the_original_spacetime_orientation_native_metric_and_entire_collared_core_have_one_true_smooth_global_spin_lift
    (H:ClassificationInput (M:=M) (S:=S)) {time:ℝ} (D:RestActualOriginalPhysicalEndReceipt H time)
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
    (r:ContinuousMap (OrbitSpace H.flow H.outside) B) (ι:ContinuousMap B (OrbitSpace H.flow H.outside)) (right:∀y,r (ι y)=y)
    (deform:(ContinuousMap.id (OrbitSpace H.flow H.outside)).Homotopy (ι.comp r)) (fixed:∀t x,r (deform (t,x))=r x)
    (K₀:Set (Finset J)) (e:B≃ₜactualSpinBarycentricUnderlying K₀) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (sy:∀v y,y∈(A.chart v).target→∀i j,A.metric v y i j=A.metric v y j i)
    (po:∀v y,y∈(A.chart v).target→∀w:Tangent,w≠0→0<spinPhysicalQuadratic (A.metric v y) w)
    (smooth:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (owner:J→OrbitSpace H.flow H.outside) (mark:∀j,(A.chart (owner j)).source=r ⁻¹' actualSpinPhysicalOpenStar K₀ e {j})
    (sel:(OrbitSpace H.flow H.outside)→J) (selected:∀x,x∈(A.chart (owner (sel x))).source)
    (tb:∀t,∃a∈K₀,Finset.univ.image (vertex t)⊆a) (fb:∀f,∃a∈K₀,Finset.univ.image (tri f)⊆a)
    (triangles:∀a:ActualSpinPhysicalNerveTriangle K₀,∃f:Inner⊕Outer,tri f=actualSpinNerveFaceVertices a)
    (lab:(OrbitSpace H.flow H.outside)→J) (chart:∀v,(A.chart v).source=r ⁻¹' actualSpinPhysicalOpenStar K₀ e {lab v})
    (BE:I→Type*) [∀i,Fintype (BE i)]
    (spheres:∀i,Nonempty (ActualSpinPhysicalAngularMarkedEndData r K₀ e A (fun f:{f:Outer//i=comp f}=>tri (.inr f.val)) (BE i))) :
    let Y:=OrbitSpace H.flow H.outside
    letI : MeasurableSpace Y:=borel Y
    letI : BorelSpace Y:=⟨rfl⟩
    letI : Nonempty Y:=⟨ι base⟩
    letI : SecondCountableTopology Y:=H.actualOutsideOrbitSecondCountable
    letI : ChartedSpace SpaceModel Y:=H.actualOrbitChartedSpace
    (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p) (A.chart p).source) →
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p).symm (A.chart p).target) →
    let G₀:=A.actualSelectPhysicalCover owner sel selected
    ∃(o:RestActualSpatialClosedOrientedTwo A) (G:ActualC30RMarkedSpinLift G₀),G₀.volume=A.volume ∧
      (∀v y,y∈(A.chart v).target→ o.sign v y*o.sign v y=1) ∧
      ∀x y,G.coframe x y=actualPhysicalOrientedSpinCoframe (o.sign (owner (sel x)) y) (A.metric (owner (sel x)) y) := by
  let Y:=OrbitSpace H.flow H.outside
  let _ : MeasurableSpace Y:=borel Y
  let _ : BorelSpace Y:=⟨rfl⟩
  let _ : Nonempty Y:=⟨ι base⟩
  let _ : SecondCountableTopology Y:=H.actualOutsideOrbitSecondCountable
  let _ : ChartedSpace SpaceModel Y:=H.actualOrbitChartedSpace
  dsimp only
  intro c b
  obtain ⟨o,P,unit,frame⟩:=actual_spin_actual_original_orbit_metric_determines_its_physical_prelifts_on_all_good_pairs H D A sy po smooth
    (actual_spin_the_written_pair_domains_of_an_entire_original_collared_core_are_simply_connected_without_an_angular_covering_assumption r ι right deform fixed K₀ e A lab chart) c b
  obtain ⟨G,_,vol,same,_⟩:=actual_spin_the_genuine_core_and_its_geometrically_marked_sphere_tails_build_the_whole_true_spin_bundle_without_prescribed_angular_frames
    base K closed cover lo hi con U op inside p face join shared onFace L book comp onto adj conn vertex facet tri ed ordered two inner outer
    r ι right deform fixed K₀ e A P smooth owner mark sel selected tb fb triangles lab chart BE spheres
  exact ⟨o,G,vol,unit,fun x y=>(congrFun (same x) y).trans (frame _ _)⟩

#print axioms actual_spin_the_original_spacetime_orientation_native_metric_and_entire_collared_core_have_one_true_smooth_global_spin_lift
end
end EMClassification.Tod3.SpinObstruction