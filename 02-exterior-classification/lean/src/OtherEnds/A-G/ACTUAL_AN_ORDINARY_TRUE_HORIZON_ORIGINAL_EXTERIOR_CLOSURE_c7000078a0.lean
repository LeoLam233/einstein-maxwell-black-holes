import TOD6_OTHER_END_ACTUAL_EVERY_REAL_ORDINARY_HORIZON_POINT_IS_ON_THE_TRUE_DOC_FRONTIER_WITHOUT_AN_OLD_LAMBDA_PREMISE
import TOD6_ACTUAL_TIME_REVERSE_HORIZON_AND_RAY_REGION
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.near_each_actual_ordinary_horizon_label_the_union_of_the_two_closed_horizons_is_the_one_genuine_selected_sheet_and_every_such_point_is_in_the_true_exterior_closure
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (b:Bool) (ord:p∈(if b then H.Hplus else H.Hminus)):
    let face:=if b then H.HplusClosed else H.HminusClosed
    let other:=if b then H.HminusClosed else H.HplusClosed
    ∀ᶠ x in 𝓝 p,x∉other ∧ (x∈face→x∈closure H.outside) ∧ (x∈H.HplusClosed∪H.HminusClosed ↔ x∈face):=by
  have one(J:ClassificationInput (M:=M) (S:=S))(f:p∈J.Hplus):
      ∀ᶠ x in 𝓝 p,x∉J.HminusClosed ∧ (x∈J.HplusClosed→x∈closure J.outside):=by
    obtain ⟨a,ha,link⟩:=f.2
    let O:Set M:={x|Chronological J.g J.timeDirection a x}
    have op:IsOpen O:=chronologyActualPoint_futureOpen J.g J.g_smooth J.lorentz J.timeDirection J.direction_continuous J.timelike_direction a
    have inc:O⊆chronoFuture J.g J.timeDirection J.saturatedEnd:=fun x hx=>⟨a,ha,hx⟩
    have vis:O⊆interior (chronoFuture J.g J.timeDirection J.saturatedEnd):=interior_maximal inc op
    filter_upwards [op.mem_nhds link] with x hx
    exact ⟨fun hm=>hm.2 (vis hx),fun hp=>(J.other_end_actual_original_visible_future_horizon_is_in_the_true_DOC_frontier_without_an_old_cut_label x hp (inc hx)).1⟩
  intro face other
  cases b
  · let J:=H.horizonTimeReverse
    have jf:p∈J.Hplus:=⟨H.horizonTimeReverse_future_horizon.symm ▸ ord.1,H.horizonTimeReverse_chronoFuture.symm ▸ ord.2⟩
    have rev:=one J jf
    have hs:J.HplusClosed=H.HminusClosed:=H.horizonTimeReverse_future_horizon
    have ht:J.HminusClosed=H.HplusClosed:=by change frontier (chronoFuture J.g J.timeDirection J.saturatedEnd)=_;rw [H.horizonTimeReverse_chronoFuture];rfl
    have oe:J.outside=H.outside:=H.horizonTimeReverse_outside
    rw [hs,ht,oe] at rev
    filter_upwards [rev] with x row
    exact ⟨row.1,row.2,⟨fun h=>h.resolve_left row.1,Or.inr⟩⟩
  · filter_upwards [one H ord] with x row
    exact ⟨row.1,row.2,⟨fun h=>h.resolve_right row.1,Or.inl⟩⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.near_each_actual_ordinary_horizon_label_the_union_of_the_two_closed_horizons_is_the_one_genuine_selected_sheet_and_every_such_point_is_in_the_true_exterior_closure
