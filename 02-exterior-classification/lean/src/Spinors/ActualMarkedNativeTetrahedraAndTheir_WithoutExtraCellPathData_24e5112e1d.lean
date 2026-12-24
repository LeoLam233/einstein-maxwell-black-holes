import integration_tod3.SpinActualMarkedFourFacesAndSixEdgesForceTheGenuineBoundarySquaredIdentity

/-! On a genuine geometric marking all face samples, tetrahedral
samples and paths needed to read the actual spin obstruction are
intrinsic. The two barycentres belong to the same contractible
physical common star, including for faces meeting an infinite collar.
No list of connected cells, interpolating paths, or face measures is
passed to the quaternion calculation. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter Tod4 SpinClifford
open scoped Topology BigOperators ContDiff unitInterval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {J:Type*} [Fintype J] [DecidableEq J]

def actualSpinNativeBarycenterOnItsOriginalSimplex (K:Set (Finset J)) (t:Finset J) (ht:t.Nonempty)
    (book:∃s∈K,t⊆s) : actualSpinBarycentricUnderlying K:= by
  refine ⟨actualSpinPhysicalFaceBarycenter t,?_⟩
  obtain ⟨s,hs,sub⟩:=book
  obtain ⟨p,_⟩:=actual_spin_the_barycenter_of_the_actual_face_is_positive_unit_mass_and_supported_on_it t ht
  exact ⟨s,hs,p.1,p.2.1,fun i hi=>p.2.2 i (fun ht=>hi (sub ht))⟩

theorem actual_spin_the_marked_barycenter_of_a_larger_physical_simplex_lies_in_every_original_face_star
    {X C:Type*} [TopologicalSpace X] [TopologicalSpace C]
    (r:ContinuousMap X C) (inc:ContinuousMap C X) (right:∀p,r (inc p)=p)
    (K:Set (Finset J)) (e:C≃ₜactualSpinBarycentricUnderlying K) (a t:Finset J) (incA:a⊆t)
    (ht:t.Nonempty) (book:∃s∈K,t⊆s) :
    inc (e.symm (actualSpinNativeBarycenterOnItsOriginalSimplex K t ht book)) ∈ r ⁻¹' actualSpinPhysicalOpenStar K e a := by
  change ∀k∈a,0<(e (r (inc (e.symm _)))).val k
  rw [right,e.apply_symm_apply]
  exact fun k hk=>(actual_spin_the_barycenter_of_the_actual_face_is_positive_unit_mass_and_supported_on_it t ht).2 k (incA hk)

theorem actual_spin_each_geometric_tetrahedral_face_label_is_an_original_marked_vertex
    {J':Type*} (v:Fin 4→J') (i:Fin 4) (j:Fin 3) : ∃a:Fin 4,actualSpinTetrahedronFaceVertices v i j=v a := by
  fin_cases i <;> fin_cases j <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩

theorem actual_spin_every_native_tetrahedral_chain_has_zero_true_quaternion_face_charge_from_its_geometric_marking
    {X C T F:Type*} [TopologicalSpace X] [TopologicalSpace C] [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    (r:ContinuousMap X C) (inc:ContinuousMap C X) (right:∀p,r (inc p)=p)
    (H:(ContinuousMap.id X).Homotopy (inc.comp r)) (fixed:∀t x,r (H (t,x))=r x)
    (K:Set (Finset J)) (e:C≃ₜactualSpinBarycentricUnderlying K) {A:ActualSpatialMetricAtlas X}
    (P:ActualC30RMarkedSpinPrelift A) (smooth:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (owner:J→X) (mark:∀j,(A.chart (owner j)).source=r ⁻¹' actualSpinPhysicalOpenStar K e {j})
    (vert:T→Fin 4→J) (face:T→Fin 4→F) (tri:F→Fin 3→J)
    (ordered:∀t i,tri (face t i)=actualSpinTetrahedronFaceVertices (vert t) i)
    (tb:∀t,∃s∈K,Finset.univ.image (vert t)⊆s) (fb:∀f,∃s∈K,Finset.univ.image (tri f)⊆s) :
    let c:=fun f=>inc (e.symm (actualSpinNativeBarycenterOnItsOriginalSimplex K (Finset.univ.image (tri f))
      (Finset.univ_nonempty.image _) (fb f)))
    let d:=fun f=>P.defect (owner (tri f 0)) (owner (tri f 1)) (owner (tri f 2)) (c f)
    ∀z,actualSpinFaceChargeLinear d (actualSpinNativeTetrahedralBoundary face z)=0 := by
  intro c d
  let vertices:=fun t=>owner ∘ vert t
  let labels:=fun f=>owner ∘ tri f
  let sg:=fun f=>Finset.univ.image (tri f)
  let bg:=fun t=>Finset.univ.image (vert t)
  let mid:=fun t=>inc (e.symm (actualSpinNativeBarycenterOnItsOriginalSimplex K (bg t)
    (Finset.univ_nonempty.image _) (tb t)))
  let cell:=fun t i=>r ⁻¹' actualSpinPhysicalOpenStar K e (sg (face t i))
  have sub (t:T) (i:Fin 4) : sg (face t i)⊆bg t:=by
    intro a ha
    obtain ⟨j,_,eq⟩:=Finset.mem_image.mp ha
    rw [←eq,ordered]
    obtain ⟨k,hk⟩:=actual_spin_each_geometric_tetrahedral_face_label_is_an_original_marked_vertex (vert t) i j
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,hk.symm⟩
  have aff (t:T) (i:Fin 4) : c (face t i)∈cell t i:=actual_spin_the_marked_barycenter_of_a_larger_physical_simplex_lies_in_every_original_face_star
    r inc right K e _ _ (fun _ h=>h) _ _
  have interior (t:T) (i:Fin 4) : mid t∈cell t i:=actual_spin_the_marked_barycenter_of_a_larger_physical_simplex_lies_in_every_original_face_star
    r inc right K e _ _ (sub t i) _ _
  have acts (t:T) (i:Fin 4) : IsPreconnected (cell t i):=by
    obtain ⟨_,ct,_,_⟩:=actual_spin_marked_barycentric_stars_stay_genuine_good_domains_on_the_full_noncompact_collared_exterior
      r inc right H fixed K e (sg (face t i)) (Finset.univ_nonempty.image _) ⟨_,aff t i⟩
    let _ : ContractibleSpace (cell t i):=ct
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have covers (t:T) (i:Fin 4) (x:X) (hx:x∈cell t i) (j:Fin 3) : x∈(A.chart (labels (face t i) j)).source:=by
    change x∈(A.chart (owner (tri (face t i) j))).source
    rw [mark];change ∀k∈({tri (face t i) j}:Finset J),0<(e (r x)).val k
    intro k hk
    rw [Finset.mem_singleton.mp hk]
    exact hx _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  apply actual_spin_coboundary_of_the_true_quaternion_obstruction_vanishes_on_all_tetrahedral_chains P smooth vertices face labels c mid cell ?_ acts
    (fun t i=>⟨aff t i,interior t i⟩) covers (actualSpinNativeTetrahedralBoundary face) (actual_spin_one_physical_tetrahedron_generates_exactly_its_original_four_faces face)
  intro t i;funext j
  change owner (tri (face t i) j)=_
  rw [ordered];fin_cases i <;> fin_cases j <;> rfl

#print axioms actual_spin_the_marked_barycenter_of_a_larger_physical_simplex_lies_in_every_original_face_star
#print axioms actual_spin_every_native_tetrahedral_chain_has_zero_true_quaternion_face_charge_from_its_geometric_marking
end
end EMClassification.Tod3.SpinObstruction