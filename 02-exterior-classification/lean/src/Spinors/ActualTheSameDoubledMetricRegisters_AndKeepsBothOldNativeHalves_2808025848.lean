import integration_tod3.SpinActualSelectingTheNewPhysicalSphericalCrossingChartsPreservesTheSameOriginalBulkVolumeExactly

/-! Keep the two actual old half atlases verbatim away from the
compact seam. At a seam point use the unique real spherical room
whose collar contains it. The resulting chart system has the same
physical Gram and volume, and true smooth changes also between two
new written rooms. This is precisely the atlas selection needed by
the actual half-lift and angular seam-sign constructions. -/
namespace EMClassification.Tod3.SpinEnd
open Set Function Filter MeasureTheory Tod4 SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7600000

variable {M I : Type*} [TopologicalSpace M]

theorem ActualExtraPhysicalMetricRooms.actual_all_two_true_coordinate_choices_have_their_full_smooth_transition_at_every_same_overlap_point
    {A : ActualSpatialMetricAtlas M} (R : ActualExtraPhysicalMetricRooms A I)
    (old : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q)) :
    ∀ p q x, x∈(R.combinedChart p).source → x∈(R.combinedChart q).source →
      ContDiffAt ℝ ∞ (R.combinedChart q ∘ (R.combinedChart p).symm) (R.combinedChart p x) := by
  intro p q x hp hq
  rcases p with p | i <;> rcases q with q | j
  · change x∈(A.chart p).source at hp
    change x∈(A.chart q).source at hq
    have written : A.chart p x∈(A.spinOverlap p q : Set SpaceModel) := by
      refine ⟨(A.chart p).map_source hp,?_⟩
      change (A.chart p).symm (A.chart p x)∈(A.chart q).source
      rwa [(A.chart p).left_inv hp]
    exact (old p q _ written).contDiffAt ((A.spinOverlap p q).isOpen.mem_nhds written)
  · exact R.fromOld j p x hq hp
  · exact R.toOld i q x hp hq
  · exact (actual_spin_any_two_extra_true_angular_collars_of_one_original_spatial_metric_are_mutually_compatible_without_extra_overlap_laws
      A R.chart R.metric R.toOld R.fromOld R.metricToOld R.metricFromOld i j x hp hq).1

theorem actual_spin_the_same_doubled_atlas_keeps_both_literal_old_halves_and_chooses_each_genuine_unique_spherical_chart_on_its_own_seam
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
    (A : ActualSpatialMetricAtlas M) (R : ActualExtraPhysicalMetricRooms A I) (s : M→ℝ) (o : I→M)
    (old : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (seam : ∀ x, s x=0 → ∃ i, x∈(R.chart i).source)
    (anchor : ∀ i, s (o i)=0 ∧ o i∈(R.chart i).source)
    (disj : Pairwise (fun i j => Disjoint (R.chart i).source (R.chart j).source)) :
    ∃ C : ActualSpatialMetricAtlas M, C.volume=A.volume ∧
      (∀x, s x≠0 → C.chart x=A.chart x ∧ C.metric x=A.metric x) ∧
      (∀i, C.chart (o i)=R.chart i ∧ C.metric (o i)=R.metric i) ∧
      (∀i x,s x=0 → x∈(C.chart (o i)).source → C.chart x=C.chart (o i) ∧ C.metric x=C.metric (o i)) ∧
      (∀x,s x=0 → ∃i,x∈(C.chart (o i)).source) ∧
      Pairwise (fun i j => Disjoint (C.chart (o i)).source (C.chart (o j)).source) ∧
      ∀ p q,ContDiffOn ℝ ∞ (C.transition p q) (C.spinOverlap p q) := by
  classical
  let pick : M→M⊕I := fun x => if h : s x=0 then Sum.inr (Classical.choose (seam x h)) else Sum.inl x
  have own (i : I) (x : M) (h : s x=0) (hx : x∈(R.chart i).source) : pick x=.inr i := by
    let j := Classical.choose (seam x h)
    have hj : x∈(R.chart j).source := Classical.choose_spec (seam x h)
    have e : j=i := by
      by_contra ne
      exact Set.disjoint_left.mp (disj ne) hj hx
    change (if h : s x=0 then Sum.inr (Classical.choose (seam x h)) else Sum.inl x)=.inr i
    rw [dite_eq_left h]
    exact congrArg (fun k : I=>(Sum.inr k : M⊕I)) e
  have cov (x : M) : x∈(R.combinedChart (pick x)).source := by
    by_cases h : s x=0
    · rw [show pick x=.inr (Classical.choose (seam x h)) by simp [pick,h]]
      exact Classical.choose_spec (seam x h)
    · rw [show pick x=.inl x by simp [pick,h]]
      exact A.memSource x
  let C := R.selectedSamePhysicalMetricAtlas pick cov
  have fixed (i : I) : C.chart (o i)=R.chart i ∧ C.metric (o i)=R.metric i :=
    R.actual_chosen_extra_chart_and_gram_are_registered_literally pick cov (o i) i (own i (o i) (anchor i).1 (anchor i).2)
  refine ⟨C,R.actual_selection_of_the_genuine_new_crossing_charts_preserves_the_full_original_physical_volume pick cov,?_,fixed,?_,?_,?_,?_⟩
  · intro x h
    have e : pick x=.inl x := by simp [pick,h]
    change R.combinedChart (pick x)=A.chart x ∧ R.combinedMetric (pick x)=A.metric x
    rw [e]
    exact ⟨rfl,rfl⟩
  · intro i x sx hx
    rw [(fixed i).1] at hx
    have c := R.actual_chosen_extra_chart_and_gram_are_registered_literally pick cov x i (own i x sx hx)
    exact ⟨c.1.trans (fixed i).1.symm,c.2.trans (fixed i).2.symm⟩
  · intro x h
    obtain ⟨i,hi⟩ := seam x h
    exact ⟨i,(fixed i).1.symm ▸ hi⟩
  · intro i j ne
    rw [(fixed i).1,(fixed j).1]
    exact disj ne
  · intro p q y hy
    let x := (C.chart p).symm y
    have hp : x∈(C.chart p).source := (C.chart p).map_target hy.1
    have hq : x∈(C.chart q).source := hy.2
    have point : C.chart p x=y := (C.chart p).right_inv hy.1
    have d := R.actual_all_two_true_coordinate_choices_have_their_full_smooth_transition_at_every_same_overlap_point
      old (pick p) (pick q) x hp hq
    change ContDiffAt ℝ ∞ (C.transition p q) (C.chart p x) at d
    rw [point] at d
    exact d.contDiffWithinAt

#print axioms ActualExtraPhysicalMetricRooms.actual_all_two_true_coordinate_choices_have_their_full_smooth_transition_at_every_same_overlap_point
#print axioms actual_spin_the_same_doubled_atlas_keeps_both_literal_old_halves_and_chooses_each_genuine_unique_spherical_chart_on_its_own_seam
end
end EMClassification.Tod3.SpinEnd
