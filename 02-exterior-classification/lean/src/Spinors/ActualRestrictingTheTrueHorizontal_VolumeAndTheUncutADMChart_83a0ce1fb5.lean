import integration_tod3.SpinActualReindexedPhysicalGoodCoverPreservesTheOriginalMetricVolumeAndSpinTransitions

/-! Restrict the *same* horizontal metric into subordinate star rooms.
The untruncated far chart can be held literally fixed. This turns
subordination of genuine geometric stars to their physical charts into
the exact-source equality used by the existing spin construction. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {M:Type*} [TopologicalSpace M]

namespace ActualSpatialMetricAtlas

def physicalSameMetricRoomRestrictions (A:ActualSpatialMetricAtlas M)
    (O:M→Set M) (op:∀p,IsOpen (O p)) (center:∀p,p∈O p):ActualSpatialMetricAtlas M where
  chart p:=(A.chart p).restr (O p)
  memSource p:=by
    rw [OpenPartialHomeomorph.restr_source,(op p).interior_eq]
    exact ⟨A.memSource p,center p⟩
  metric:=A.metric
  metricPositive p x hx:=A.metricPositive p x (by
    rw [OpenPartialHomeomorph.restr_target] at hx
    exact hx.1)
  metricSmooth p i j:=(A.metricSmooth p i j).mono (by
    rw [OpenPartialHomeomorph.restr_target]
    exact inter_subset_left)
  transitionDiff p q x hx:=by
    rw [OpenPartialHomeomorph.restr_source,OpenPartialHomeomorph.restr_source] at hx
    simpa only [OpenPartialHomeomorph.restr_apply,OpenPartialHomeomorph.restr_symm_apply] using
      A.transitionDiff p q x ⟨hx.1.1,hx.2.1⟩
  metricTransition p q x hx:=by
    rw [OpenPartialHomeomorph.restr_source,OpenPartialHomeomorph.restr_source] at hx
    simpa only [OpenPartialHomeomorph.restr_apply,OpenPartialHomeomorph.restr_symm_apply] using
      A.metricTransition p q x ⟨hx.1.1,hx.2.1⟩

theorem physical_same_metric_room_source_is_exact_and_any_whole_original_end_chart_is_unchanged
    (A:ActualSpatialMetricAtlas M) (O:M→Set M) (op:∀p,IsOpen (O p)) (center:∀p,p∈O p):
    let B:=A.physicalSameMetricRoomRestrictions O op center
    (∀p,O p⊆(A.chart p).source→(B.chart p).source=O p) ∧
    (∀p,(A.chart p).source⊆O p→B.chart p=A.chart p) ∧
    B.metric=A.metric ∧ B.transition=A.transition:=by
  intro B
  refine ⟨?_,?_,rfl,?_⟩
  · intro p sub
    change ((A.chart p).restr (O p)).source=O p
    rw [OpenPartialHomeomorph.restr_source,(op p).interior_eq,Set.inter_eq_right.mpr sub]
  · intro p sub
    exact OpenPartialHomeomorph.restr_eq_of_source_subset sub
  · funext p q y
    simp only [B,physicalSameMetricRoomRestrictions,ActualSpatialMetricAtlas.transition,
      OpenPartialHomeomorph.restr_apply,OpenPartialHomeomorph.restr_symm_apply]

variable [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]

theorem actual_physical_same_metric_on_subordinate_star_rooms_has_the_same_full_global_riemannian_volume
    (A:ActualSpatialMetricAtlas M) (O:M→Set M) (op:∀p,IsOpen (O p)) (center:∀p,p∈O p):
    (A.physicalSameMetricRoomRestrictions O op center).volume=A.volume:=by
  let B:=A.physicalSameMetricRoomRestrictions O op center
  let U:=fun x=>(B.chart x).source
  have ho (p:M):IsOpen (U p):=(B.chart p).open_source
  have cover:univ⊆⋃p,U p:=fun x _=>mem_iUnion.mpr ⟨x,B.memSource x⟩
  obtain ⟨f,fc⟩:=isLindelof_univ.indexed_countable_subcover U ho cover
  ext S Sm
  obtain ⟨P,Pm,sub,disj,union⟩:=rayFlux_disjoint_borel_pieces S (U ∘ f) Sm
    (fun n=>(ho (f n)).measurableSet) (fun x _=>fc (mem_univ x))
  have rows (n:ℕ):B.volume (P n)=A.volume (P n):=by
    have small:P n⊆(B.chart (f n)).source:=sub n
    have big:P n⊆(A.chart (f n)).source:=by
      intro x hx
      have q:=small hx
      change x∈((A.chart (f n)).restr (O (f n))).source at q
      rw [OpenPartialHomeomorph.restr_source] at q
      exact q.1
    rw [B.actual_spatial_volume_read_in_writing (f n) (Pm n) small,
      A.actual_spatial_volume_read_in_writing (f n) (Pm n) big]
    simp only [B,physicalSameMetricRoomRestrictions,OpenPartialHomeomorph.restr_apply]
  change B.volume S=A.volume S
  calc
    _=B.volume (⋃n,P n):=by rw [union]
    _=∑' n,B.volume (P n):=measure_iUnion disj Pm
    _=∑' n,A.volume (P n):=tsum_congr rows
    _=_:=by rw [←measure_iUnion disj Pm,union]

end ActualSpatialMetricAtlas

#print axioms ActualSpatialMetricAtlas.physical_same_metric_room_source_is_exact_and_any_whole_original_end_chart_is_unchanged
#print axioms ActualSpatialMetricAtlas.actual_physical_same_metric_on_subordinate_star_rooms_has_the_same_full_global_riemannian_volume
end
end EMClassification.Tod3.SpinClifford
