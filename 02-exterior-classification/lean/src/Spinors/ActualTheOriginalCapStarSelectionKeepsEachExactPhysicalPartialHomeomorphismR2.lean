import integration_tod3.SpinActualTheEntireOldPhysicalManifoldIsDenseInItsOwnFilledSpaceWithPreciselyTheseMissingMarkedCenters
import integration_tod3.SpinActualAFineCappedMeshRestrictsTheOriginalMetricToItsExactOldStarsR2
import integration_tod3.SpinActualAllDeepPhysicalStarsInOneOriginalCoordinateGiveTheCompleteUncutADMSpinFrame

/-! In the genuine finite cap, the ordinary rooms are the images of
old physical charts, and the cap rooms are the images of the old
punctured polar windows plus their own centre. A sufficiently fine
geometric refinement chooses native labels on closed stars. Near
each distinguished centre only one old label survives, so the same
uncut original coordinate used for its Dirac asymptotics is available
without another independently chosen physical atlas. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter Topology MeasureTheory Tod4 SpinClifford
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7200000

variable {M I J : Type*} [TopologicalSpace M] [Fintype J] [DecidableEq J]

theorem actual_spin_one_subordinate_filled_mesh_produces_the_exact_restrictions_of_its_selected_original_partial_homeomorphisms
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
    (D : ActualSpinOriginalEndFilling M I SpaceModel) (A : ActualSpatialMetricAtlas M)
    (anchor : I → M) (tail : ∀ i, (D.tails i : Set M) ⊆ (A.chart (anchor i)).source)
    (K : Set (Finset J)) (e : D.Carrier ≃ₜ actualSpinBarycentricUnderlying K)
    (vertices : ∀ j, ∃ s ∈ K, ({j}:Finset J) ⊆ s)
    (S : J → Set D.Carrier) (closed : ∀ j, IsClosed (S j))
    (inn : ∀ j, actualSpinPhysicalOpenStar K e {j} ⊆ S j)
    (subordinate : ∀ j, (∃ p, S j ⊆ D.old '' (A.chart p).source) ∨ ∃ i, S j ⊆ range (D.cap i)) :
    ∃ (C : ActualSpatialMetricAtlas M) (owner : J → M) (sel : M → J) (mark : J → M ⊕ I),
      Injective owner ∧ (∀ j, sel (owner j) = j) ∧
      (∀ x, (C.chart x).source = D.old ⁻¹' actualSpinPhysicalOpenStar K e {sel x}) ∧
      (∀ x, C.chart x = (A.chart (Sum.elim id anchor (mark (sel x)))).restr
        (D.old ⁻¹' actualSpinPhysicalOpenStar K e {sel x})) ∧
      (∀ x, (C.chart x : M → SpaceModel) = A.chart (Sum.elim id anchor (mark (sel x)))) ∧
      (∀ x, C.metric x = A.metric (Sum.elim id anchor (mark (sel x)))) ∧ C.volume = A.volume ∧
      (∀ j i, D.added i ∈ actualSpinPhysicalOpenStar K e {j} → mark j = .inr i) ∧
      ∀ i, ∃ W : Set D.Carrier, IsOpen W ∧ D.added i ∈ W ∧ ∀ p x,
        D.old x ∈ W → x ∈ (C.chart p).source → (C.chart p : M → SpaceModel) = A.chart (anchor i) := by
  classical
  let U := fun j => actualSpinPhysicalOpenStar K e {j}
  have oldSide (p : M) : D.old '' (A.chart p).source ⊆ range D.old := image_subset_range _ _
  obtain ⟨mark,incl,markCenter⟩ := actual_spin_a_subordinate_filled_star_selects_its_actual_old_room_or_its_unique_original_center
    D.old D.added S (fun p => D.old '' (A.chart p).source) (fun i => range (D.cap i))
    D.actual_original_image_missing_is_exactly_the_original_new_marked_centers oldSide
    (fun i => ⟨D.point,D.cap_center i⟩) (fun _ _ ne => D.distinct_caps_disjoint ne) subordinate
  let room := Sum.elim id anchor ∘ mark
  have marked (j : J) : D.old ⁻¹' U j ⊆ (A.chart (room j)).source := by
    intro x hx
    have z := incl j (inn j hx)
    rcases k : mark j with p | i
    · rw [k] at z
      obtain ⟨y,hy,he⟩ := z
      have eq := D.old_injective he
      simpa only [room,Function.comp_apply,k,Sum.elim_inl,id_eq,eq] using hy
    · rw [k] at z
      have over : D.old x ∈ range D.old ∩ range (D.cap i) := ⟨mem_range_self x,z⟩
      rw [D.actual_overlap i] at over
      obtain ⟨y,hy,he⟩ := over
      have eq := D.old_injective he
      simpa only [room,Function.comp_apply,k,Sum.elim_inr,eq] using tail i hy
  obtain ⟨C,owner,sel,inj,fixed,source,exactRestr,read,gram,_,volume⟩ :=
    actual_spin_the_old_physical_atlas_can_be_restricted_to_the_entire_finite_filled_star_cover_with_its_exact_volume
      D.old D.old_continuous D.actual_old_points_approach_every_new_end_center_through_the_very_same_true_polar_chart
      K e vertices A room marked
  refine ⟨C,owner,sel,mark,inj,fixed,source,exactRestr,read,gram,volume,fun j i h => markCenter j i (inn j h),?_⟩
  intro i
  obtain ⟨W,op,center,exactRoom⟩ := actual_spin_sufficiently_near_each_original_center_all_active_native_stars_use_its_one_true_old_room
    U S inn closed D.added mark markCenter i
  refine ⟨W,op,center,?_⟩
  intro p x h₁ h₂
  have act : D.old x ∈ U (sel p) := by rw [source p] at h₂; exact h₂
  rw [read p]
  change (A.chart (Sum.elim id anchor (mark (sel p))) : M → SpaceModel) = A.chart (anchor i)
  rw [exactRoom _ h₁ _ act,Sum.elim_inr]

#print axioms actual_spin_one_subordinate_filled_mesh_produces_the_exact_restrictions_of_its_selected_original_partial_homeomorphisms
end
end EMClassification.Tod3.SpinObstruction