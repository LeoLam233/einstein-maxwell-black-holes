import TOD6_OTHER_END_ACTUAL_C30R_EVERY_GENUINE_MIXED_FINITE_EDGE_HAS_A_SINGLE_SELECTION_OF_SIGNED_PHYSICAL_GENERATOR_MARKS_WITHOUT_CHOOSING_COORDINATES_OR_REQUIRING_A_GLOBAL_OBSERVER_R3
import TOD6_OTHER_END_ACTUAL_C30R_ANY_GENUINE_HORIZON_TANGENT_OF_THE_ACTUAL_ORDINARY_FINITE_EDGE_LAUNCHES_A_FUTURE_AFFINE_RAY_AVOIDING_THE_ENTIRE_ORIGINAL_SECTION_CLOSURE_AT_EVERY_POSITIVE_ATTAINED_TIME_R5
import TOD6_OTHER_END_ACTUAL_C30R_THE_TRUE_ORDINARY_PAST_FINITE_SECTION_USES_ITS_ORIGINAL_ACAUSAL_COPY_AND_PHYSICAL_METRIC_TO_EXCLUDE_BOTH_SIGNED_PROJECTIVE_AFFINE_RETURNS_WITHOUT_A_NEW_SECTION_OR_A_REVERSED_AFFINE_CLOCK_R6
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SMOOTHED_FINITE_FACE_OWNS_ITS_AMBIENT_DEFINING_FUNCTION_AND_POSITIVE_NULL_DIFFERENTIAL_R2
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

namespace ClassificationInput
variable [MeasurableSpace M][BorelSpace M]

/-- All geometry is read from the same marked finite face of the actual smoothed section.
`core` is the physical cut (inside the DOC); `C` is its selected finite edge in the
separated closure, not its ambient projection. No additional achronal sheet is registered. -/
structure ActualMixedFiniteSectionPhysicalChart
    (H:ClassificationInput (M:=M) (S:=S))(core:Set H.outside)
    (C:Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)))(l:C) where
  m:M
  source:l.val.point∈(extChartAt STModel m).source
  F:OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel
  h:SpaceModel→ℝ
  written:(extChartAt STModel m) l.val.point∈F.target
  level:(F.symm ((extChartAt STModel m) l.val.point)).1=h (F.symm ((extChartAt STModel m) l.val.point)).2
  smoothPrice:let e:=extChartAt STModel m
    let K:Set M:={w|∃a:SpaceModel,(h a,a)∈F.source ∧ F (h a,a)=e w}
    ∀ᶠ w in 𝓝 l.val.point,w∈K→let x:=e w;let q:=F.symm x
      ContDiffAt ℝ ∞ F.symm x ∧ ContDiffAt ℝ ∞ h q.2 ∧ ∃d>0,∀v:SpaceTimeModel,‖v‖=1→
      chartB (coordTensor H.g m) x v v≤0→chartB (coordTensor H.g m) x v (writtenTime H.timeDirection m x)≤0→
        let a:=fderiv ℝ F.symm x v;d≤a.1-fderiv ℝ h q.2 a.2
  selected:let e:=extChartAt STModel m
    let K:Set M:={w|∃a:SpaceModel,(h a,a)∈F.source ∧ F (h a,a)=e w}
    ∀ᶠ x in 𝓝 l.val,x∈C↔x.point∈K∩(H.HplusClosed∪H.HminusClosed)
  interiorRead:let e:=extChartAt STModel m
    let K:Set M:={w|∃a:SpaceModel,(h a,a)∈F.source ∧ F (h a,a)=e w}
    ∀ᶠ w in 𝓝 l.val.point,w∈K→w∈H.outside→w∈Subtype.val '' core

theorem ActualMixedFiniteSectionPhysicalChart.center_on_graph
    {H:ClassificationInput (M:=M) (S:=S)}{core:Set H.outside}
    {C:Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))}{l:C}
    (D:H.ActualMixedFiniteSectionPhysicalChart core C l):
    ∃a:SpaceModel,(D.h a,a)∈D.F.source ∧ D.F (D.h a,a)=(extChartAt STModel D.m) l.val.point:=by
  let x:=(extChartAt STModel D.m) l.val.point
  let q:=D.F.symm x
  have eq:(D.h q.2,q.2)=q:=Prod.ext D.level.symm rfl
  refine ⟨q.2,eq.symm ▸ D.F.map_target D.written,?_⟩
  exact (congrArg (fun a:ℝ×SpaceModel=>D.F a) eq).trans (D.F.right_inv D.written)

/-- No segment-read, affine nonreturn premise, or signed observer is supplied. For an
ordinary point the canonical mark already comes with its own native sheet arc. -/
theorem ActualMixedFiniteSectionPhysicalChart.the_ordinary_intrinsic_mark_of_this_same_actual_cut_cannot_meet_its_entire_physical_closure_after_any_positive_attained_affine_time
    {H:ClassificationInput (M:=M) (S:=S)}{core:Set H.outside}
    {C:Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))}{l:C}
    (D:H.ActualMixedFiniteSectionPhysicalChart core C l)
    (ac:∀x y:H.outside,x∈core→y∈core→CausalIn H.g H.timeDirection H.outside x y→x=y)
    {k:C→Bool×(M×SpaceTimeModel)}(mk:H.IntrinsicMixedFiniteSectionMark C k)
    (ordinary:l.val.point∉H.HplusClosed∩H.HminusClosed):
    ∀t∈H.originalCenteredAffineDomain (k l).2,0<t→(H.originalCenteredAffinePhase (k l).2 t).1∉closure (Subtype.val '' core):=by
  classical
  let p:=l.val.point
  let z:=(k l).2
  let v:SpaceTimeModel:=z.2
  let e:=extChartAt STModel D.m
  let K:Set M:={w|∃a:SpaceModel,(D.h a,a)∈D.F.source ∧ D.F (D.h a,a)=e w}
  have pk:p∈K:=D.center_on_graph
  obtain ⟨fs,hs,d,dp,price⟩:=D.smoothPrice.self_of_nhds pk
  obtain ⟨ρ,sm,zero,rep,_,kernel⟩:=H.actualS1_the_same_native_smooth_graph_at_its_real_finite_face_pays_a_true_ambient_defining_function_and_null_sign p D.m D.source D.F D.h D.written D.level fs hs d dp price
  have slot:(p,v)=z:=Prod.ext (mk l).1.symm rfl
  have data:=(mk l).2.2.2 ordinary
  intro t att pos
  have actual:t∈H.originalCenteredAffineDomain (p,v):=slot.symm ▸ att
  cases sg:(k l).1
  · rw [sg] at data
    let B:=H.horizonTimeReverse
    obtain ⟨C',equal,ac'⟩:=reversing_the_time_direction_on_the_very_same_exterior_preserves_acausality_of_the_same_section_with_exactly_the_same_ambient_image H.g H.timeDirection H.outside B.outside H.horizonTimeReverse_outside core ac
    have inside:∀ᶠ w in 𝓝 p,w∈K→w∈B.outside→w∈Subtype.val '' C':=by
      rw [equal,H.horizonTimeReverse_outside];exact D.interiorRead
    obtain ⟨isNull,future,γ,g0,cv,stay,der⟩:=data.2.1
    obtain ⟨dom,path⟩:=H.reversing_the_time_orientation_of_the_original_metric_preserves_the_whole_signed_maximal_affine_domain_and_the_exact_same_true_physical_event_and_velocity_for_each_launch (p,v)
    have forbid:=B.the_actual_future_null_ray_launched_along_any_ordinary_horizon_tangent_of_the_true_spacelike_finite_section_never_hits_the_ambient_closure_of_that_section_at_any_positive_attained_affine_time C' ac' p v data.1 K ρ sm zero rep kernel inside isNull future γ g0 cv stay der t pos (dom.symm ▸ actual)
    rw [path actual,equal,slot] at forbid
    exact forbid
  · rw [sg] at data
    obtain ⟨isNull,future,γ,g0,cv,stay,der⟩:=data.2.1
    have forbid:=H.the_actual_future_null_ray_launched_along_any_ordinary_horizon_tangent_of_the_true_spacelike_finite_section_never_hits_the_ambient_closure_of_that_section_at_any_positive_attained_affine_time core ac p v data.1 K ρ sm zero rep kernel D.interiorRead isNull future γ g0 cv stay der t pos actual
    rw [slot] at forbid
    exact forbid
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualMixedFiniteSectionPhysicalChart.the_ordinary_intrinsic_mark_of_this_same_actual_cut_cannot_meet_its_entire_physical_closure_after_any_positive_attained_affine_time
