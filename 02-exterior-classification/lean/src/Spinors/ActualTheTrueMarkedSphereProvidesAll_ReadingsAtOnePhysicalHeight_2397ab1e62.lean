import integration_tod3.SpinActualGenuinePhysicalClippedCoreIncidencesAndIndependentSphereFramesGiveTheEntireSameVolumeSpinLift

namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function Tod4 SpinClifford PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {J X B C F E:Type*} [Fintype J] [DecidableEq J] [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace C]

omit [Fintype J] [DecidableEq J] in
theorem actual_spin_each_ordered_edge_of_a_true_boundary_triangle_has_two_of_its_original_vertices
    (tri:Fin 3→J) (i:Fin 3) (j:Fin 2):∃l:Fin 3,actualSpinOrientedTriangleEdges tri i j=tri l := by
  fin_cases i <;> fin_cases j <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩

theorem actual_spin_a_marked_boundary_sphere_at_one_true_collar_height_produces_all_its_physical_edge_cells_and_the_complete_boundary_book
    {A:ActualSpatialMetricAtlas X} (P:ActualC30RMarkedSpinPrelift A) (frame:ActualSpinLocalReadOfIndependentCollarFrame P)
    (K:Set (Finset J)) (e:B≃ₜactualSpinBarycentricUnderlying K) (k:ContinuousMap B X)
    (inside:∀z,k z∈frame.window) (owner:J→X)
    (read:∀z j,k z∈(A.chart (owner j)).source ↔ 0<(e z).val j)
    (tri:F→Fin 3→J) (edge:F→Fin 3→E) (pair:E→Fin 2→J)
    (ordered:∀f i,pair (edge f i)=actualSpinOrientedTriangleEdges (tri f) i)
    (flags:(F×Fin 3)≃(E×Fin 2)) (mark:∀x,(flags x).1=edge x.1 x.2)
    (fb:∀f,∃s∈K,Finset.univ.image (tri f)⊆s) :
    let center:=fun f=>k (e.symm (actualSpinNativeBarycenterOnItsOriginalSimplex K (Finset.univ.image (tri f)) (Finset.univ_nonempty.image _) (fb f)))
    Nonempty (ActualSpinExternallyFramedBoundaryBook P E (fun f=>owner ∘ tri f) center) := by
  classical
  intro center
  let fs:=fun f=>Finset.univ.image (tri f)
  let es:=fun a=>Finset.univ.image (pair a)
  have inc (f:F) (i:Fin 3):es (edge f i)⊆fs f:=by
    intro j hj
    obtain ⟨k,_,hk⟩:=Finset.mem_image.mp hj
    rw [ordered] at hk
    obtain ⟨l,hl⟩:=actual_spin_each_ordered_edge_of_a_true_boundary_triangle_has_two_of_its_original_vertices (tri f) i k
    exact Finset.mem_image.mpr ⟨l,Finset.mem_univ _,hl.symm.trans hk⟩
  have eb (a:E):∃s∈K,es a⊆s:=by
    let x:=flags.symm (a,0)
    have h:a=edge x.1 x.2:=by simpa only [x,Equiv.apply_symm_apply] using mark x
    obtain ⟨s,hs,sub⟩:=fb x.1
    exact ⟨s,hs,h.symm ▸ (inc x.1 x.2).trans sub⟩
  let mid:=fun a=>e.symm (actualSpinNativeBarycenterOnItsOriginalSimplex K (es a) (Finset.univ_nonempty.image _) (eb a))
  let V:=fun a=>actualSpinPhysicalOpenStar K e (es a)
  have edgeIn (a:E):mid a∈V a:=by
    intro j hj
    change 0<(e (e.symm _)).val j
    rw [e.apply_symm_apply]
    exact (actual_spin_the_barycenter_of_the_actual_face_is_positive_unit_mass_and_supported_on_it (es a) (Finset.univ_nonempty.image _)).2 j hj
  have faceIn (f:F) (i:Fin 3):e.symm (actualSpinNativeBarycenterOnItsOriginalSimplex K (fs f) (Finset.univ_nonempty.image _) (fb f))∈V (edge f i):=by
    intro j hj
    change 0<(e (e.symm _)).val j
    rw [e.apply_symm_apply]
    exact (actual_spin_the_barycenter_of_the_actual_face_is_positive_unit_mass_and_supported_on_it (fs f) (Finset.univ_nonempty.image _)).2 j (inc f i hj)
  refine ⟨{
    collar:=frame
    edge:=edge
    pair:=fun a=>owner ∘ pair a
    edgePoint:=fun a=>k (mid a)
    cell:=fun f i=>k '' V (edge f i)
    ordered:=?_
    connected:=?_
    shared:=?_
    chart:=?_
    twice:=flags
    mark:=mark }⟩
  · intro f i
    rw [ordered]
    funext j;fin_cases i <;> fin_cases j <;> rfl
  · intro f i
    let a:=edge f i
    have ct:= (actual_spin_barycentric_registration_makes_the_actual_physical_star_open_and_contractible K e (es a) (Finset.univ_nonempty.image _) ⟨mid a,edgeIn a⟩).2.1
    let _ : ContractibleSpace (V a):=ct
    have con:IsPreconnected (V a):=isPreconnected_iff_preconnectedSpace.mpr inferInstance
    exact con.image k k.continuous.continuousOn
  · intro f i
    exact ⟨⟨_,faceIn f i,rfl⟩,⟨_,edgeIn (edge f i),rfl⟩⟩
  · intro f i x hx
    obtain ⟨z,hz,rfl⟩:=hx
    have h (j:Fin 2):k z∈(A.chart (owner (pair (edge f i) j))).source:=
      (read z _).mpr (hz _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    exact ⟨inside z,h 0,h 1⟩

theorem actual_spin_the_true_face_obstruction_at_a_displaced_spherical_height_is_the_original_clipped_core_charge
    (r:ContinuousMap X C) (inc:ContinuousMap C X) (right:∀y,r (inc y)=y)
    (H:(ContinuousMap.id X).Homotopy (inc.comp r)) (fixed:∀t x,r (H (t,x))=r x)
    (K:Set (Finset J)) (e:C≃ₜactualSpinBarycentricUnderlying K) {A:ActualSpatialMetricAtlas X}
    (P:ActualC30RMarkedSpinPrelift A) (smooth:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (owner:J→X) (mark:∀j,(A.chart (owner j)).source=r ⁻¹' actualSpinPhysicalOpenStar K e {j})
    (tri:Fin 3→J) (fb:∃s∈K,Finset.univ.image tri⊆s) (x:X)
    (height: (e (r x)).val=actualSpinPhysicalFaceBarycenter (Finset.univ.image tri)) :
    let y:=inc (e.symm (actualSpinNativeBarycenterOnItsOriginalSimplex K (Finset.univ.image tri) (Finset.univ_nonempty.image _) fb))
    P.defect (owner (tri 0)) (owner (tri 1)) (owner (tri 2)) y=P.defect (owner (tri 0)) (owner (tri 1)) (owner (tri 2)) x := by
  intro y
  let s:=Finset.univ.image tri
  let V:=r ⁻¹' actualSpinPhysicalOpenStar K e s
  have ne:s.Nonempty:=Finset.univ_nonempty.image _
  have ym:y∈V:=actual_spin_the_marked_barycenter_of_a_larger_physical_simplex_lies_in_every_original_face_star r inc right K e s s (fun _ h=>h) ne fb
  have xm:x∈V:=by
    intro j hj;change 0<(e (r x)).val j;rw [height]
    exact (actual_spin_the_barycenter_of_the_actual_face_is_positive_unit_mass_and_supported_on_it s ne).2 j hj
  have sub (v:X) (hv:v∈V) (i:Fin 3):v∈(A.chart (owner (tri i))).source:=by
    rw [mark];intro j hj
    have eq:j=tri i:=Finset.mem_singleton.mp hj
    exact eq.symm ▸ hv _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  obtain ⟨_,ct,_,_⟩:=actual_spin_marked_barycentric_stars_stay_genuine_good_domains_on_the_full_noncompact_collared_exterior r inc right H fixed K e s ne ⟨x,xm⟩
  let _ : ContractibleSpace V:=ct
  exact actual_spin_real_triple_defect_constant_between_physical_points P smooth _ _ _ V
    (isPreconnected_iff_preconnectedSpace.mpr inferInstance)
    (fun v hv=>⟨sub v hv 0,sub v hv 1,sub v hv 2⟩) y x ym xm

#print axioms actual_spin_a_marked_boundary_sphere_at_one_true_collar_height_produces_all_its_physical_edge_cells_and_the_complete_boundary_book
#print axioms actual_spin_the_true_face_obstruction_at_a_displaced_spherical_height_is_the_original_clipped_core_charge
end
end EMClassification.Tod3.SpinObstruction