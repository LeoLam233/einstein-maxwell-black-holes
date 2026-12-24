import DOC_STATIONARY_CLOCK_R2
import CHRONOLOGY_ACTUAL_POINT_OPEN_COMBINED_R2
import TOD4_TOD5_S1_ACTUAL_ORDINARY_HORIZON_LABEL_IS_THE_FULL_ORIGINAL_EXTERIOR_GERM_R2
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

theorem ClassificationInput.the_ambient_closure_and_every_separated_closure_of_the_same_original_DOC_acausal_cut_have_no_chronologically_related_endpoints_in_either_direction_including_coincident_events
    (H:ClassificationInput (M:=M) (S:=S)) (C:Set H.outside)
    (ac:∀x y:H.outside,x∈C→y∈C→CausalIn H.g H.timeDirection H.outside x y→x=y):
    let U: Set M:=Subtype.val '' C
    let L:=OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    (∀x∈closure U,∀y∈closure U,¬Chronological H.g H.timeDirection x y) ∧
    ∀(D:Set L),OriginalExteriorSideGerm.point '' D⊆U→∀x∈closure D,∀y∈closure D,
      ¬Chronological H.g H.timeDirection x.point y.point:=by
  intro U L
  let R:=Chronological H.g H.timeDirection
  have base:∀x∈U,∀y∈U,¬R x y:=by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    have e:=ac x y hx hy (H.outside_causal_of_chronological h)
    subst y;exact H.outside_chronological_irrefl x h
  have right:∀x∈U,∀y∈closure U,¬R x y:=by
    intro x hx
    have o:IsOpen {y|R x y}:=chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction x
    exact fun _ hy=>(closure_minimal (show U⊆{y|R x y}ᶜ from fun y r=>base x hx y r) o.isClosed_compl) hy
  have both:∀x∈closure U,∀y∈closure U,¬R x y:=by
    intro x hx y hy
    have o:IsOpen {x|R x y}:=chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction y
    exact (closure_minimal (show U⊆{x|R x y}ᶜ from fun z hz=>right z hz y hy) o.isClosed_compl) hx
  refine ⟨both,?_⟩
  intro D inside
  have into:D⊆OriginalExteriorSideGerm.point ⁻¹' closure U:=fun l hl=>subset_closure (inside ⟨l,hl,rfl⟩)
  have full:=closure_minimal into (isClosed_closure.preimage OriginalExteriorSideGerm.point_continuous)
  exact fun x hx y hy=>both x.point (full hx) y.point (full hy)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_ambient_closure_and_every_separated_closure_of_the_same_original_DOC_acausal_cut_have_no_chronologically_related_endpoints_in_either_direction_including_coincident_events
