import integration_tod3.SpinActualAnyTwoAddedRealSphericalCrossingChartsInheritTheirCompatibilityThroughTheSameOriginalGramAtThePoint

/-! The actual selected doubled atlas can include the genuine whole
spherical collars without demanding those were its previous chart
choices. Old and new charts are references to one physical metric.
No additional metric transition between two new spherical charts
is asked for. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10100000

variable {M I : Type*} [TopologicalSpace M]

structure ActualExtraPhysicalMetricRooms (A : ActualSpatialMetricAtlas M) (I : Type*) where
  chart : I→OpenPartialHomeomorph M SpaceModel
  metric : I→SpatialCov2
  positive : ∀ i x,x∈(chart i).target→0<(metric i x).det
  smooth : ∀ i j k,ContDiffOn ℝ ∞ (fun y=>metric i y j k) (chart i).target
  toOld : ∀ i p x,x∈(chart i).source→x∈(A.chart p).source→ContDiffAt ℝ ∞ (A.chart p ∘ (chart i).symm) (chart i x)
  fromOld : ∀ i p x,x∈(chart i).source→x∈(A.chart p).source→ContDiffAt ℝ ∞ (chart i ∘ (A.chart p).symm) (A.chart p x)
  metricToOld : ∀ i p x,x∈(chart i).source→x∈(A.chart p).source→metric i (chart i x)=
    actualNativeSpatialMetricPull (A.metric p) (A.chart p ∘ (chart i).symm) (chart i x)
  metricFromOld : ∀ i p x,x∈(chart i).source→x∈(A.chart p).source→A.metric p (A.chart p x)=
    actualNativeSpatialMetricPull (metric i) (chart i ∘ (A.chart p).symm) (A.chart p x)

namespace ActualExtraPhysicalMetricRooms
variable {A : ActualSpatialMetricAtlas M}

def combinedChart (B : ActualExtraPhysicalMetricRooms A I) : M⊕I→OpenPartialHomeomorph M SpaceModel
  | .inl p=>A.chart p
  | .inr i=>B.chart i

def combinedMetric (B : ActualExtraPhysicalMetricRooms A I) : M⊕I→SpatialCov2
  | .inl p=>A.metric p
  | .inr i=>B.metric i

theorem actual_combined_room_compatibility (B : ActualExtraPhysicalMetricRooms A I)
    (p q : M⊕I) (x : M)
    (hp : x∈(B.combinedChart p).source) (hq : x∈(B.combinedChart q).source) :
    DifferentiableAt ℝ (B.combinedChart q ∘ (B.combinedChart p).symm) (B.combinedChart p x) ∧
    B.combinedMetric p (B.combinedChart p x)=actualNativeSpatialMetricPull (B.combinedMetric q)
      (B.combinedChart q ∘ (B.combinedChart p).symm) (B.combinedChart p x) := by
  cases p with
  | inl p =>
    cases q with
    | inl q => exact ⟨A.transitionDiff p q x ⟨hp,hq⟩,A.metricTransition p q x ⟨hp,hq⟩⟩
    | inr j => exact ⟨(B.fromOld j p x hq hp).differentiableAt (by simp),B.metricFromOld j p x hq hp⟩
  | inr i =>
    cases q with
    | inl q => exact ⟨(B.toOld i q x hp hq).differentiableAt (by simp),B.metricToOld i q x hp hq⟩
    | inr j =>
      have re := actual_spin_any_two_extra_true_angular_collars_of_one_original_spatial_metric_are_mutually_compatible_without_extra_overlap_laws
        A B.chart B.metric B.toOld B.fromOld B.metricToOld B.metricFromOld i j x hp hq
      exact ⟨re.1.differentiableAt (by simp),re.2⟩

def selectedSamePhysicalMetricAtlas (B : ActualExtraPhysicalMetricRooms A I)
    (pick : M→M⊕I) (covers : ∀ x,x∈(B.combinedChart (pick x)).source) :
    ActualSpatialMetricAtlas M where
  chart := B.combinedChart ∘ pick
  memSource := covers
  metric := B.combinedMetric ∘ pick
  metricPositive p y hy := by
    have P (j : M⊕I) (z : SpaceModel) (hz : z∈(B.combinedChart j).target) : 0<(B.combinedMetric j z).det := by
      cases j with
      | inl q => exact A.metricPositive q z hz
      | inr i => exact B.positive i z hz
    exact P (pick p) y hy
  metricSmooth p i j := by
    change ContDiffOn ℝ ∞ (fun y=>B.combinedMetric (pick p) y i j) (B.combinedChart (pick p)).target
    cases pick p with
    | inl q => exact A.metricSmooth q i j
    | inr r => exact B.smooth r i j
  transitionDiff p q x h := (B.actual_combined_room_compatibility (pick p) (pick q) x h.1 h.2).1
  metricTransition p q x h := (B.actual_combined_room_compatibility (pick p) (pick q) x h.1 h.2).2

theorem actual_chosen_extra_chart_and_gram_are_registered_literally
    (B : ActualExtraPhysicalMetricRooms A I) (pick : M→M⊕I)
    (covers : ∀ x,x∈(B.combinedChart (pick x)).source) (p : M) (i : I) (e : pick p=.inr i) :
    (B.selectedSamePhysicalMetricAtlas pick covers).chart p=B.chart i ∧
      (B.selectedSamePhysicalMetricAtlas pick covers).metric p=B.metric i := by
  change B.combinedChart (pick p)=B.chart i ∧ B.combinedMetric (pick p)=B.metric i
  rw [e]
  exact ⟨rfl,rfl⟩

end ActualExtraPhysicalMetricRooms

#print axioms ActualExtraPhysicalMetricRooms.actual_combined_room_compatibility
#print axioms ActualExtraPhysicalMetricRooms.selectedSamePhysicalMetricAtlas
#print axioms ActualExtraPhysicalMetricRooms.actual_chosen_extra_chart_and_gram_are_registered_literally
end
end EMClassification.Tod3.SpinEnd