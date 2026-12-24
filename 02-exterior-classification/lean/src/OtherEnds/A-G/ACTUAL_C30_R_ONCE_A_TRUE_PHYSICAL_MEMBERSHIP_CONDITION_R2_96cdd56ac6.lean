import TOD6_HORIZON_GENERATOR_ACTUAL_AMBIENT_PUSHUP
import DOC_SET_GEOMETRY_R2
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

theorem ClassificationInput.an_actual_causal_tail_visible_from_the_original_end_cannot_meet_the_opposite_closed_horizon_in_its_respective_direction
    (H:ClassificationInput (M:=M) (S:=S)) :
    (∀{u v:M},u∈chronoFuture H.g H.timeDirection H.saturatedEnd→CausalReach H.g H.timeDirection u v→v∉H.HminusClosed) ∧
    (∀{u v:M},u∈chronoPast H.g H.timeDirection H.saturatedEnd→CausalReach H.g H.timeDirection v u→v∉H.HplusClosed):=by
  let f:=chronoFuture H.g H.timeDirection H.saturatedEnd
  let p:=chronoPast H.g H.timeDirection H.saturatedEnd
  have fo:IsOpen f:=by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨e,he,ex⟩
    exact mem_of_superset ((chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction e).mem_nhds ex) (fun y ye=>⟨e,he,ye⟩)
  have po:IsOpen p:=by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨e,he,xe⟩
    exact mem_of_superset ((chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction e).mem_nhds xe) (fun y ye=>⟨e,he,ye⟩)
  constructor
  · intro u v ordinary tail
    obtain ⟨e,em,reach⟩:=ordinary
    have up:=actual_ambient_causal_absorbs_strict H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction tail
    have vp:v∈f:=⟨e,em,up.1 e reach⟩
    intro hfront
    have z:v∈frontier f:=hfront
    rw [frontier,fo.interior_eq] at z
    exact z.2 vp
  · intro u v ordinary tail
    obtain ⟨e,em,reach⟩:=ordinary
    have up:=actual_ambient_causal_absorbs_strict H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction tail
    have vp:v∈p:=⟨e,em,up.2 e reach⟩
    intro hfront
    have z:v∈frontier p:=hfront
    rw [frontier,po.interior_eq] at z
    exact z.2 vp
end
end EMClassification
#print axioms EMClassification.ClassificationInput.an_actual_causal_tail_visible_from_the_original_end_cannot_meet_the_opposite_closed_horizon_in_its_respective_direction
