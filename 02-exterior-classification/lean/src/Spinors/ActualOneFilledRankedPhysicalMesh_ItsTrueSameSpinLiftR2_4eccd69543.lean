import integration_tod3.SpinActualOnePhysicalClosedCapWithItsOwnRankedSphericalLinksHasTheNativeSpinCorrectionR2
import integration_tod3.SpinActualTheOneCappedGeometricStarCoverHasItsPhysicalSmoothPreliftAndTrueConstantFaceDefectsR2

/-! Evaluate the actual native quaternion defect at true old points
of the face and tetrahedron stars selected by the one filled mesh.
Its face equation is the actual mesh incidence row, and the only
functional correction is the one proved from the real spherical
links. This closes the spin obstruction for that mesh, leaving no
independently supplied path, sign or face/tetrahedron sample. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter Topology MeasureTheory Tod4 SpinClifford
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

variable {M B J : Type*} [TopologicalSpace M] [TopologicalSpace B] [Fintype J] [LinearOrder J]

local instance actualSpinSampledRankedNativeCellsAreFinite (K : Set (Finset J)) (n : ℕ) :
    Fintype (ActualSpinRankedNativeCell K n) := Fintype.ofFinite _

theorem actual_spin_the_actual_old_prelift_on_one_filled_mesh_with_its_own_realized_spherical_links_has_a_genuine_original_global_spin_lift
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
    (old : M → B) (dense : DenseRange old)
    (K : Set (Finset J)) [LocallyPathConnectedSpace (actualSpinBarycentricUnderlying K)]
    [SimplyConnectedSpace (actualSpinBarycentricUnderlying K)]
    (e : B ≃ₜ actualSpinBarycentricUnderlying K) (base : actualSpinBarycentricUnderlying K)
    (down : ∀ s t : Finset J, t ∈ K → s ⊆ t → s.Nonempty → s ∈ K)
    (pure : ∀ s ∈ K, ∃ t : ActualSpinRankedNativeCell K 4, s ⊆ t.val)
    (edge : ActualSpinRankedNativeCell K 2)
    (zeroSphere : ∀ f : ActualSpinRankedNativeCell K 3,
      Nonempty (actualSpinBarycentricUnderlying (actualSpinSameFiniteGeometricLink K f.val) ≃ Fin 2))
    (circle : ∀ e : ActualSpinRankedNativeCell K 2,
      PreconnectedSpace (actualSpinBarycentricUnderlying (actualSpinSameFiniteGeometricLink K e.val)))
    (sphere : ∀ v : ActualSpinRankedNativeCell K 1,
      LocallyPathConnectedSpace (actualSpinBarycentricUnderlying (actualSpinSameFiniteGeometricLink K v.val)) ∧
      SimplyConnectedSpace (actualSpinBarycentricUnderlying (actualSpinSameFiniteGeometricLink K v.val)))
    (A : ActualSpatialMetricAtlas M) (F : ActualC30RMarkedSpinPrelift A)
    (owner : J → M) (sel : M → J) (cover : ∀ x, x ∈ (A.chart (owner (sel x))).source)
    (star : ∀ j, (A.chart (owner j)).source = old ⁻¹' actualSpinPhysicalOpenStar K e {j})
    (constant : ∀ a b c x y, x ∈ (A.chart (owner a)).source → x ∈ (A.chart (owner b)).source → x ∈ (A.chart (owner c)).source →
      y ∈ (A.chart (owner a)).source → y ∈ (A.chart (owner b)).source → y ∈ (A.chart (owner c)).source →
      F.defect (owner a) (owner b) (owner c) x = F.defect (owner a) (owner b) (owner c) y) :
    let C := A.actualSelectPhysicalCover owner sel cover
    ∃ G : ActualC30RMarkedSpinLift C, C.volume=A.volume ∧
      ∀ x, G.coframe x = F.coframe (owner (sel x)) := by
  classical
  intro C
  let Tr := ActualSpinRankedNativeCell K 3
  let Te := ActualSpinRankedNativeCell K 4
  let tri : Tr → Fin 3 → J := fun t => actualSpinOrderedNativeCell t
  let vert : Te → Fin 4 → J := fun t => actualSpinOrderedNativeCell t
  let fac : Te → Fin 4 → Tr := fun t i => actualSpinDeleteNativeCellVertex down (by decide : 0<3) t i
  let ed := actualSpinRankedEdgeName edge
  let d₃ := actualSpinRankedNativeD₃ down
  let d₂ := actualSpinRankedNativeD₂ edge
  have sample (s : Finset J) (ks : s ∈ K) (sn : s.Nonempty) :
      ∃ x : M, ∀ j ∈ s, x ∈ (A.chart (owner j)).source := by
    let z := actualSpinNativeClosedCellBarycenter K s sn ks
    have hZ : e.symm z ∈ actualSpinPhysicalOpenStar K e s := by
      change ∀ i∈s,0<(e (e.symm z)).val i
      rw [e.apply_symm_apply]
      exact (actual_spin_the_barycenter_of_the_actual_face_is_positive_unit_mass_and_supported_on_it s sn).2
    obtain ⟨x,hx⟩ := actual_spin_each_nonempty_exact_filled_common_star_samples_one_genuine_original_point
      old dense K e s sn ⟨_,hZ⟩
    refine ⟨x,?_⟩
    intro j hj
    rw [star j]
    change ∀ i ∈ ({j}:Finset J),0<(e (old x)).val i
    intro i hi
    rw [Finset.mem_singleton.mp hi]
    exact hx j hj
  have sampleTri (t : Tr) : ∃ x : M, ∀ i, x ∈ (A.chart (owner (tri t i))).source := by
    obtain ⟨x,hx⟩ := sample t.val t.property.1 (Finset.card_pos.mp (by rw [t.property.2]; decide))
    exact ⟨x,fun i => hx _ (actual_spin_increasing_vertex_is_in_the_original_finite_face _ _ i)⟩
  have sampleTet (t : Te) : ∃ x : M, ∀ i, x ∈ (A.chart (owner (vert t i))).source := by
    obtain ⟨x,hx⟩ := sample t.val t.property.1 (Finset.card_pos.mp (by rw [t.property.2]; decide))
    exact ⟨x,fun i => hx _ (actual_spin_increasing_vertex_is_in_the_original_finite_face _ _ i)⟩
  choose point pts using sampleTri
  choose mid mids using sampleTet
  have register (a b c : J) (x : M) (ab : a<b) (bc : b<c)
      (ax : x ∈ (A.chart (owner a)).source) (bx : x ∈ (A.chart (owner b)).source) (cx : x ∈ (A.chart (owner c)).source) :
      ∃ f : Tr, tri f=![a,b,c] ∧ d₂ (Pi.single f 1)=Pi.single (ed a b) 1+Pi.single (ed b c) 1+Pi.single (ed a c) 1 := by
    have read (j : J) (h : x ∈ (A.chart (owner j)).source) : 0<(e (old x)).val j := by
      rw [star j] at h
      exact h j (Finset.mem_singleton_self j)
    obtain ⟨w,kw,hw⟩ := (e (old x)).property
    let s : Finset J := {a,b,c}
    have positive (j : J) (hj : j∈s) : 0<(e (old x)).val j := by
      change j∈({a,b,c}:Finset J) at hj
      rcases Finset.mem_insert.mp hj with eq | hj
      · rw [eq];exact read a ax
      · rcases Finset.mem_insert.mp hj with eq | hj
        · rw [eq];exact read b bx
        · rw [Finset.mem_singleton.mp hj]
          exact read c cx
    have active : s ⊆ w := by
      intro j hj
      by_contra hn
      exact (positive j hj).ne' (hw.2.2 j hn)
    let t : Tr := ⟨s,down _ _ kw active (Finset.insert_nonempty ..),
      Finset.card_triple_eq_three_iff.mpr ⟨ab.ne,(ab.trans bc).ne,bc.ne⟩⟩
    have same : tri t= ![a,b,c] := by
      symm
      funext i
      refine actual_spin_any_increasing_native_listing_of_the_same_cardinality_is_the_single_rank_listing t.val t.property.2 _ ?_ ?_ i
      · intro i
        fin_cases i <;> simp [s,t]
      · apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        fin_cases i
        · exact ab
        · exact bc
    refine ⟨t,same,?_⟩
    change actualSpinNativeTriangleBoundary tri ed (Pi.single t 1)=_
    rw [actual_spin_single_native_triangle_has_its_three_specific_marked_edges]
    unfold actualSpinNativeTriangleEdgeRow
    rw [same]
    rfl
  obtain ⟨_,correction⟩ :=
    actual_spin_the_actual_closed_cap_and_the_true_sphere_links_of_its_own_finite_mesh_pay_the_entire_native_degree_two_cocycle_correction
      base down pure edge zeroSphere circle sphere
  obtain ⟨G,_,vol,frame,_⟩ :=
    actual_spin_the_physical_prelift_defect_on_the_filled_nerve_is_a_true_cocycle_and_uses_the_closed_cell_correction_on_the_original_metric
      F owner sel cover constant tri vert fac point mid ed pts mids
      (actual_spin_the_true_four_face_boundary_uses_its_own_ordered_three_vertex_rows down) d₃ d₂
      (actual_spin_one_physical_tetrahedron_generates_exactly_its_original_four_faces fac) register correction
  exact ⟨G,vol,frame⟩

#print axioms actual_spin_the_actual_old_prelift_on_one_filled_mesh_with_its_own_realized_spherical_links_has_a_genuine_original_global_spin_lift
end
end EMClassification.Tod3.SpinObstruction