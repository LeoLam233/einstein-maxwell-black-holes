import CHRONOLOGY_ACTUAL_POINT_OPEN_COMBINED_R2
import DOC_STATIONARY_CLOCK_R2
import TOD6_ACTUAL_HORIZON_CLOSED_STATIONARY_GERM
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

theorem ClassificationInput.points_strictly_between_actual_closed_past_and_future_horizons_are_in_the_genuine_DOC_and_one_visible_ordinary_face_gives_its_corresponding_local_version
    (H:ClassificationInput (M:=M) (S:=S)):
    let R:=Chronological H.g H.timeDirection
    let P:=chronoPast H.g H.timeDirection H.saturatedEnd
    let F:=chronoFuture H.g H.timeDirection H.saturatedEnd
    (∀a b:M,a∈H.HplusClosed→R b a→b∈P) ∧
    (∀a b:M,a∈H.HminusClosed→R a b→b∈F) ∧
    (∀a b c:M,a∈H.HminusClosed→c∈H.HplusClosed→R a b→R b c→b∈H.outside) ∧
    (∀p∈H.Hplus,∀ᶠ b in 𝓝 p,(∃a∈H.HplusClosed,R b a)→b∈H.outside) ∧
    ∀p∈H.Hminus,∀ᶠ b in 𝓝 p,(∃a∈H.HminusClosed,R a b)→b∈H.outside:=by
  intro R P F
  have ro(a:M):IsOpen {b|R a b}:=chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction a
  have lo(a:M):IsOpen {b|R b a}:=chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction a
  have past(a b:M)(wall:a∈H.HplusClosed)(ch:R b a):b∈P:=by
    have cl:a∈closure P:=frontier_subset_closure wall
    obtain ⟨z,hz,mem⟩:=(mem_closure_iff.mp cl) {z|R b z} (ro b) ch
    obtain ⟨e,xe,le⟩:=mem;exact ⟨e,xe,hz.trans le⟩
  have future(a b:M)(wall:a∈H.HminusClosed)(ch:R a b):b∈F:=by
    have cl:a∈closure F:=frontier_subset_closure wall
    obtain ⟨z,hz,mem⟩:=(mem_closure_iff.mp cl) {z|R z b} (lo b) ch
    obtain ⟨e,xe,le⟩:=mem;exact ⟨e,xe,le.trans hz⟩
  refine ⟨past,future,fun a b c aw cw h₁ h₂=>⟨past c b cw h₂,future a b aw h₁⟩,?_,?_⟩
  · intro p hp
    obtain ⟨e,he,hp⟩:=hp.2
    filter_upwards [(ro e).mem_nhds hp] with b hb
    rintro ⟨a,aw,rel⟩;exact ⟨past a b aw rel,e,he,hb⟩
  · intro p hp
    obtain ⟨e,he,hp⟩:=hp.2
    filter_upwards [(lo e).mem_nhds hp] with b hb
    rintro ⟨a,aw,rel⟩;exact ⟨⟨e,he,hb⟩,future a b aw rel⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.points_strictly_between_actual_closed_past_and_future_horizons_are_in_the_genuine_DOC_and_one_visible_ordinary_face_gives_its_corresponding_local_version
