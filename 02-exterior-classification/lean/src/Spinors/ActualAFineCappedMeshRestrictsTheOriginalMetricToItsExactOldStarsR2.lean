import integration_tod3.SpinActualEveryFilledCommonStarUsesTheActualRestrictedOldOpenEmbeddingOrOneIdenticalPolarRoom
import integration_tod3.SpinActualRestrictingTheTrueHorizontalPhysicalAtlasToSmallStarRoomsPreservesAllMetricReadsVolumeAndTheUncutADMChart

/-! The vertices of the auxiliary finite mesh need not belong to the
old physical manifold. A neighborhood where one barycentric weight is
greater than one half is open, and these neighborhoods are disjoint.
Density chooses their distinct owners among genuine old points. This
gives the exact open star cover of the old metric atlas, not a metric
atlas on the added points. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter Topology MeasureTheory Tod4 SpinClifford
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000

variable {M B J : Type*} [TopologicalSpace M] [TopologicalSpace B]
  [Fintype J] [DecidableEq J]

theorem actual_spin_a_finite_mesh_of_the_true_filling_uses_distinct_old_physical_points_as_its_star_owners
    (old : M → B) (dense : DenseRange old)
    (K : Set (Finset J)) (e : B ≃ₜ actualSpinBarycentricUnderlying K)
    (vert : ∀ j, ∃ s ∈ K, ({j} : Finset J) ⊆ s) :
    let U : J → Set M := fun j => old ⁻¹' actualSpinPhysicalOpenStar K e {j}
    ∃ (owner : J → M) (sel : M → J), Injective owner ∧
      (∀ j, sel (owner j) = j) ∧ (∀ j, owner j ∈ U j) ∧ ∀ x, x ∈ U (sel x) := by
  classical
  intro U
  let c : B → J → ℝ := fun z => (e z).val
  let V : J → Set B := fun j => { z | (1/2:ℝ) < c z j }
  have vo (j : J) : IsOpen (V j) :=
    isOpen_lt continuous_const ((continuous_apply j).comp (continuous_subtype_val.comp e.continuous))
  have vals (z : B) : (∀ j, 0 ≤ c z j) ∧ (∑ j, c z j) = 1 := by
    obtain ⟨s,_,rows⟩ := (e z).property
    exact ⟨rows.1,rows.2.1⟩
  have no (z : B) (i j : J) (ne : i ≠ j) (hi : z ∈ V i) (hj : z ∈ V j) : False := by
    have j₂ : j ∉ ({i}:Finset J) := by simpa using ne.symm
    have le : c z i + c z j ≤ ∑ k, c z k := by
      calc
        c z i+c z j = ∑ k ∈ ({j,i}:Finset J), c z k := by
          rw [Finset.sum_insert j₂,Finset.sum_singleton,add_comm]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => (vals z).1 k)
    rw [(vals z).2] at le
    change (1/2:ℝ) < c z i at hi
    change (1/2:ℝ) < c z j at hj
    linarith
  have candidate (j : J) : ∃ x, old x ∈ V j := by
    obtain ⟨s,ks,inS⟩ := vert j
    have hCenter := (actual_spin_the_barycenter_of_the_actual_face_is_positive_unit_mass_and_supported_on_it
      ({j}:Finset J) (Finset.singleton_nonempty j)).1
    let b : actualSpinBarycentricUnderlying K := ⟨actualSpinPhysicalFaceBarycenter {j},s,ks,
      hCenter.1,hCenter.2.1,fun i hi => hCenter.2.2 i (fun h => hi (inS h))⟩
    have h : e.symm b ∈ V j := by
      change (1/2:ℝ) < (e (e.symm b)).val j
      rw [e.apply_symm_apply]
      change (1/2:ℝ) < actualSpinPhysicalFaceBarycenter {j} j
      norm_num [actualSpinPhysicalFaceBarycenter]
    obtain ⟨y,hy,⟨x,rfl⟩⟩ := mem_closure_iff.mp (dense (e.symm b)) _ (vo j) h
    exact ⟨x,hy⟩
  choose owner own using candidate
  have inj : Injective owner := by
    intro i j eq
    by_contra ne
    exact no (old (owner i)) i j ne (own i) (eq.symm ▸ own j)
  have ho (j : J) : owner j ∈ U j := by
    have hp : (1/2:ℝ) < c (old (owner j)) j := own j
    change ∀ k ∈ ({j}:Finset J), 0 < c (old (owner j)) k
    intro k hk
    rw [Finset.mem_singleton.mp hk]
    linarith
  have inside (x : M) : ∃ j, x ∈ U j := by
    by_contra! h
    have z (j : J) : c (old x) j = 0 := by
      apply le_antisymm _ ((vals (old x)).1 j)
      apply le_of_not_gt
      intro hp
      exact h j (by simpa [U,actualSpinPhysicalOpenStar,c] using hp)
    have mass := (vals (old x)).2
    simp only [z,Finset.sum_const_zero] at mass
    norm_num at mass
  let sel : M → J := fun x => if h : x ∈ range owner then h.choose else (inside x).choose
  refine ⟨owner,sel,inj,?_,ho,?_⟩
  · intro j
    have h : owner j ∈ range owner := ⟨j,rfl⟩
    change (if h : owner j ∈ range owner then h.choose else _) = j
    rw [dite_eq_left h]
    exact inj h.choose_spec
  · intro x
    by_cases h : x ∈ range owner
    · change x ∈ U (if h : x ∈ range owner then h.choose else _)
      rw [dite_eq_left h]
      exact (congrArg (fun z=>z∈U h.choose) h.choose_spec).mp (ho h.choose)
    · change x ∈ U (if h : x ∈ range owner then h.choose else _)
      rw [dite_eq_right h]
      exact (inside x).choose_spec

theorem actual_spin_the_old_physical_atlas_can_be_restricted_to_the_entire_finite_filled_star_cover_with_its_exact_volume
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
    (old : M → B) (oc : Continuous old) (dense : DenseRange old)
    (K : Set (Finset J)) (e : B ≃ₜ actualSpinBarycentricUnderlying K)
    (vert : ∀ j, ∃ s ∈ K, ({j}:Finset J) ⊆ s)
    (A : ActualSpatialMetricAtlas M) (room : J → M)
    (sub : ∀ j, old ⁻¹' actualSpinPhysicalOpenStar K e {j} ⊆ (A.chart (room j)).source) :
    let U : J → Set M := fun j => old ⁻¹' actualSpinPhysicalOpenStar K e {j}
    ∃ (C : ActualSpatialMetricAtlas M) (owner : J → M) (sel : M → J),
      Injective owner ∧ (∀ j, sel (owner j) = j) ∧
      (∀ x, (C.chart x).source = U (sel x)) ∧
      (∀ x, C.chart x = (A.chart (room (sel x))).restr (U (sel x))) ∧
      (∀ x, (C.chart x : M → SpaceModel) = A.chart (room (sel x))) ∧
      (∀ x, C.metric x = A.metric (room (sel x))) ∧
      (∀ j, (C.chart (owner j)).source = U j) ∧ C.volume = A.volume := by
  classical
  intro U
  obtain ⟨owner,sel,inj,fixed,haveOwner,inside⟩ :=
    actual_spin_a_finite_mesh_of_the_true_filling_uses_distinct_old_physical_points_as_its_star_owners old dense K e vert
  have op (x : M) : IsOpen (U (sel x)) := by
    have ne : (actualSpinPhysicalOpenStar K e {sel x}).Nonempty := ⟨old x,inside x⟩
    exact (actual_spin_barycentric_registration_makes_the_actual_physical_star_open_and_contractible
      K e _ (Finset.singleton_nonempty _) ne).1.preimage oc
  let A₀ := A.actualSelectPhysicalCover room sel (fun x => sub (sel x) (inside x))
  let C := A₀.physicalSameMetricRoomRestrictions (U ∘ sel) op inside
  have src (x : M) : (C.chart x).source = U (sel x) :=
    (A₀.physical_same_metric_room_source_is_exact_and_any_whole_original_end_chart_is_unchanged
      (U ∘ sel) op inside).1 x (sub (sel x))
  refine ⟨C,owner,sel,inj,fixed,src,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro j
    rw [src,fixed]
  · exact (A₀.actual_physical_same_metric_on_subordinate_star_rooms_has_the_same_full_global_riemannian_volume
      (U ∘ sel) op inside).trans (A.actual_selected_label_cover_preserves_the_full_original_physical_volume
        room sel (fun x => sub (sel x) (inside x)))

#print axioms actual_spin_a_finite_mesh_of_the_true_filling_uses_distinct_old_physical_points_as_its_star_owners
#print axioms actual_spin_the_old_physical_atlas_can_be_restricted_to_the_entire_finite_filled_star_cover_with_its_exact_volume
end
end EMClassification.Tod3.SpinObstruction