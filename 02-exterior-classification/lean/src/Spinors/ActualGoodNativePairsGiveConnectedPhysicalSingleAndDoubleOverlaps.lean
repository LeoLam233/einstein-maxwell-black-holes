import integration_tod3.SpinActualPreliftFromTrueOverlaps
import integration_tod3.SpinActualReindexedPhysicalGoodCoverPreservesTheOriginalMetricVolumeAndSpinTransitions

namespace EMClassification.Tod3.SpinObstruction
open Set Function SpinClifford PairedGeometry Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem actual_spin_a_true_simply_connected_native_pair_gives_connected_physical_one_and_two_chart_overlaps
    {M:Type*} [TopologicalSpace M] (A:ActualSpatialMetricAtlas M)
    (good:∀p q,Nonempty (A.spinOverlap p q)→SimplyConnectedSpace (A.spinOverlap p q)) :
    (∀p,IsPreconnected (A.chart p).source) ∧
      ∀p q,IsPreconnected ((A.chart p).source∩(A.chart q).source) := by
  have pair (p q:M) : IsPreconnected ((A.chart p).source∩(A.chart q).source) := by
    let e:=A.chart p
    let f:=fun y:A.spinOverlap p q=>e.symm y.val
    have rangeF:range f=e.source∩(A.chart q).source:=by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨e.map_target y.property.1,y.property.2⟩
      · rintro ⟨hx,hy⟩
        have ry:e.symm (e x)∈(A.chart q).source:=(e.left_inv hx).symm ▸ hy
        exact ⟨⟨e x,e.map_source hx,ry⟩,e.left_inv hx⟩
    change IsPreconnected (e.source∩(A.chart q).source)
    rw [←rangeF]
    by_cases h:Nonempty (A.spinOverlap p q)
    · let _ : SimplyConnectedSpace (A.spinOverlap p q):=good p q h
      have c:Continuous f:=continuous_iff_continuousAt.mpr fun y=>(e.symm.continuousAt y.property.1).comp continuous_subtype_val.continuousAt
      exact isPreconnected_range c
    · have r:range f=∅:=eq_empty_iff_forall_notMem.mpr fun _ ⟨y,_⟩=>h ⟨y⟩
      rw [r];exact isPreconnected_empty
  exact ⟨fun p=>by simpa only [inter_self] using pair p p,pair⟩

#print axioms actual_spin_a_true_simply_connected_native_pair_gives_connected_physical_one_and_two_chart_overlaps
end
end EMClassification.Tod3.SpinObstruction
