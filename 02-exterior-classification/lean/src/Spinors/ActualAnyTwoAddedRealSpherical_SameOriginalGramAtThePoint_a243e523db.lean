import integration_tod3.SpinActualOnePhysicalIsometryReadAtEachPointAutomaticallyPropagatesToEveryChartOfTheSameAtlas

/-! The complete true annular charts can be registered while
keeping the real doubled metric atlas: mixed transitions with the
old atlas suffice. Any two new charts use the old chart centered
at the actual overlap point as an intermediate; the same tensor
pulls compose by their actual chain rule. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12800000

variable {M I : Type*} [TopologicalSpace M]

theorem actual_spin_two_genuine_registered_physical_charts_are_compatible_using_the_old_metric_room_at_their_same_overlap_event
    (A : ActualSpatialMetricAtlas M) (e f : OpenPartialHomeomorph M SpaceModel) (g h : SpatialCov2)
    (x : M) (xe : x∈e.source) (xf : x∈f.source)
    (d₁ : ContDiffAt ℝ ∞ (A.chart x ∘ e.symm) (e x))
    (d₂ : ContDiffAt ℝ ∞ (f ∘ (A.chart x).symm) (A.chart x x))
    (reg₁ : g (e x)=actualNativeSpatialMetricPull (A.metric x) (A.chart x ∘ e.symm) (e x))
    (reg₂ : A.metric x (A.chart x x)=actualNativeSpatialMetricPull h (f ∘ (A.chart x).symm) (A.chart x x)) :
    ContDiffAt ℝ ∞ (f ∘ e.symm) (e x) ∧
      g (e x)=actualNativeSpatialMetricPull h (f ∘ e.symm) (e x) := by
  let F := A.chart x ∘ e.symm
  let G := f ∘ (A.chart x).symm
  let y := e x
  have Fy : F y=A.chart x x := congrArg (A.chart x) (e.left_inv xe)
  have D₂ : ContDiffAt ℝ ∞ G (F y) := Fy.symm ▸ d₂
  let W := e.target∩e.symm ⁻¹' (A.chart x).source
  have Wo : IsOpen W := e.symm.continuousOn.isOpen_inter_preimage e.open_target (A.chart x).open_source
  have inW : y∈W := by
    refine ⟨e.map_source xe,?_⟩
    change e.symm (e x)∈(A.chart x).source
    rw [e.left_inv xe]
    exact A.memSource x
  have E : f ∘ e.symm=ᶠ[𝓝 y]G ∘ F := (Wo.eventually_mem inW).mono fun z hz=>by
    have T : e.symm z∈(A.chart x).source := hz.2
    change f (e.symm z)=f ((A.chart x).symm (A.chart x (e.symm z)))
    exact (congrArg f ((A.chart x).left_inv T)).symm
  have H : A.metric x (F y)=actualNativeSpatialMetricPull h G (F y) := Fy.symm ▸ reg₂
  refine ⟨(D₂.comp y d₁).congr_of_eventuallyEq E,?_⟩
  calc
    g y=actualNativeSpatialMetricPull (A.metric x) F y := reg₁
    _=actualNativeSpatialMetricPull (actualNativeSpatialMetricPull h G) F y := by
      unfold actualNativeSpatialMetricPull
      rw [H]
      rfl
    _=actualNativeSpatialMetricPull h (G ∘ F) y :=
      actual_spin_the_same_spatial_metric_pull_by_two_genuine_local_transitions_composes_as_a_single_pull
        h F G y (d₁.differentiableAt (by simp)) (D₂.differentiableAt (by simp))
    _=actualNativeSpatialMetricPull h (f ∘ e.symm) y := by
      unfold actualNativeSpatialMetricPull
      rw [E.fderiv_eq,E.eq_of_nhds]

theorem actual_spin_any_two_extra_true_angular_collars_of_one_original_spatial_metric_are_mutually_compatible_without_extra_overlap_laws
    (A : ActualSpatialMetricAtlas M) (e : I→OpenPartialHomeomorph M SpaceModel) (h : I→SpatialCov2)
    (t₁ : ∀ i p x,x∈(e i).source→x∈(A.chart p).source→ContDiffAt ℝ ∞ (A.chart p ∘ (e i).symm) (e i x))
    (t₂ : ∀ i p x,x∈(e i).source→x∈(A.chart p).source→ContDiffAt ℝ ∞ (e i ∘ (A.chart p).symm) (A.chart p x))
    (m₁ : ∀ i p x,x∈(e i).source→x∈(A.chart p).source→h i (e i x)=
      actualNativeSpatialMetricPull (A.metric p) (A.chart p ∘ (e i).symm) (e i x))
    (m₂ : ∀ i p x,x∈(e i).source→x∈(A.chart p).source→A.metric p (A.chart p x)=
      actualNativeSpatialMetricPull (h i) (e i ∘ (A.chart p).symm) (A.chart p x)) :
    ∀ i j x,x∈(e i).source→x∈(e j).source→
      ContDiffAt ℝ ∞ (e j ∘ (e i).symm) (e i x) ∧
      h i (e i x)=actualNativeSpatialMetricPull (h j) (e j ∘ (e i).symm) (e i x) := by
  intro i j x xi xj
  exact actual_spin_two_genuine_registered_physical_charts_are_compatible_using_the_old_metric_room_at_their_same_overlap_event
    A (e i) (e j) (h i) (h j) x xi xj (t₁ i x x xi (A.memSource x)) (t₂ j x x xj (A.memSource x))
    (m₁ i x x xi (A.memSource x)) (m₂ j x x xj (A.memSource x))

#print axioms actual_spin_two_genuine_registered_physical_charts_are_compatible_using_the_old_metric_room_at_their_same_overlap_event
#print axioms actual_spin_any_two_extra_true_angular_collars_of_one_original_spatial_metric_are_mutually_compatible_without_extra_overlap_laws
end
end EMClassification.Tod3.SpinEnd