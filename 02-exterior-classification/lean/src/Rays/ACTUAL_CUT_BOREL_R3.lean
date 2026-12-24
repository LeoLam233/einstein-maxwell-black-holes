import RAY_ACTUAL_ADMISSION_READBACK
import NULL_AREA_LOCAL_CHART_BOREL_R2
import DOC_ACTUAL_FLOWBOX_ORBIT_PROJECTION_R2

open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section

variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {time s : ℝ} {a : ActualEndUnitSphere}

theorem admittedRay_endpoint_sheet (hs : H.GoodSphere R)
    (h : H.admittedRay x₀ hR time a s) :
    H.sphereRayEndpoint R time (s,a) ∈ H.raySheet hR time := by
  obtain ⟨E,htime,hlabel,k,f,h⟩ := h
  have hP := E.shorter hs.closed Relation.ReflTransGen.refl h.reach h.start_ne_finish
  have hf := h.flight
  rw [← E.end_state,htime,hlabel] at hf
  have he := pastPhase_eq (a:=(s,H.sphereState time R a)) hf
  change (H.pastPhase (s,H.sphereState time R a)).1 ∈ H.raySheet hR time
  have hp := congrArg (Prod.fst : M × SpaceTimeModel → M) he
  rw [hp,← htime]
  exact hP

variable [MeasurableSpace M] [BorelSpace M]

theorem raySheet_measurable (hs : H.GoodSphere R) :
    MeasurableSet (H.raySheet hR time) := by
  let A := H.saturatedEnd
  have hC : chronoFuture H.g H.timeDirection A =
      ⋃ x : A, {p | Chronological H.g H.timeDirection x.val p} := by
    ext p
    simp only [chronoFuture,mem_ofPred_eq,mem_iUnion]
    exact ⟨fun ⟨q,hq,h⟩ => ⟨⟨q,hq⟩,h⟩,fun ⟨q,h⟩ => ⟨q.val,q.property,h⟩⟩
  have ho : IsOpen (chronoFuture H.g H.timeDirection A) := by
    rw [hC]
    exact isOpen_iUnion (fun x : A =>
      chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous
        H.timelike_direction x.val)
  have hD : MeasurableSet H.outside := H.actualOutside_isOpen.measurableSet
  have hc : MeasurableSet (Subtype.val '' H.closedTube R) :=
    (MeasurableEmbedding.subtype_coe hD).measurableSet_image' hs.closed.measurableSet
  exact (ho.measurableSet.diff hc).inter isClosed_frontier.measurableSet

/-- Positive rational-time admission is Borel in actual sphere labels.
The open chart and physical ray map are chosen locally, and the countable
basis supplies a countable measurable cover without choosing normal chains
measurably. -/
theorem admittedRay_fiber_measurable (hs : H.GoodSphere R) :
    MeasurableSet {a | H.admittedRay x₀ hR time a s} := by
  classical
  let A : Set ActualEndUnitSphere := {a | H.admittedRay x₀ hR time a s}
  change MeasurableSet A
  apply measurableSet_from_local_basis (isBasis_countableBasis _) (countable_countableBasis _)
  intro a ha
  obtain ⟨E,htime,hlabel,k,f,h⟩ := ha
  obtain ⟨p,F,hF,_,hnear⟩ := h.hasBeamIn hs
  rw [hlabel,htime] at hnear
  have hF' : ContDiffAt ℝ (1+1) F (s,a.val) := hlabel ▸ hF
  let j : ActualEndUnitSphere → ℝ × SpaceModel := fun b => (s,b.val)
  have hj : Continuous j := continuous_const.prodMk continuous_subtype_val
  have hj' : Tendsto j (𝓝 a) (𝓝 (s,a.val)) := hj.continuousAt.tendsto
  have hloc : {b : ActualEndUnitSphere | ContDiffAt ℝ (1+1) F (s,b.val) ∧
      (F (s,b.val)).1 ∈ (extChartAt STModel p).target ∧
      H.FlightIn H.outside s (phaseOut p (F (s,b.val))) (H.sphereState time R b)} ∈ 𝓝 a := by
    filter_upwards [hj'.eventually (hF'.eventually (by simp)), hj'.eventually hnear] with b hb hB
    exact ⟨hb,hB b.property⟩
  obtain ⟨U,hU,hopen,haU⟩ := mem_nhds_iff.mp hloc
  let X : ActualEndUnitSphere → M := fun b => (phaseOut p (F (s,b.val))).1
  have hfData (b : ActualEndUnitSphere) (hb : b ∈ U) :
      H.sphereRayEndpoint R time (s,b) = X b :=
    congrArg Prod.fst (pastPhase_eq (a:=(s,H.sphereState time R b)) (hU hb).2.2.forget)
  have hX : ContinuousOn X U := by
    apply (continuousOn_extChartAt_symm p).comp
    · intro b hb
      have hfc : ContinuousAt (fun z => (F z).1) (j b) := (hU hb).1.fst.continuousAt
      exact (hfc.comp (f:=j) hj.continuousAt).continuousWithinAt
    · exact fun b hb => (hU hb).2.1
  refine ⟨U,hopen,haU,?_⟩
  have he : U ∩ A = U ∩ X ⁻¹' H.raySheet hR time := by
    ext b
    constructor
    · intro hb
      have hp := admittedRay_endpoint_sheet hs hb.2
      rw [hfData b hb.1] at hp
      exact ⟨hb.1,hp⟩
    · intro hb
      exact ⟨hb.1,(hU hb.1).2.2.admitted_at_boundary hs h.pos hb.2⟩
  rw [he]
  let F₀ : U → M := fun b => X b.val
  have hc : Continuous F₀ := continuousOn_iff_continuous_domRestrict.mp hX
  have hm : MeasurableSet (F₀ ⁻¹' H.raySheet hR time) :=
    hc.measurable (raySheet_measurable (hR:=hR) hs)
  have hImg := (MeasurableEmbedding.subtype_coe hopen.measurableSet).measurableSet_image' hm
  have heq : Subtype.val '' (F₀ ⁻¹' H.raySheet hR time) = U ∩ X ⁻¹' H.raySheet hR time := by
    ext b
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨b.property,hb⟩
    · intro hb
      exact ⟨⟨b,hb.1⟩,hb.2,rfl⟩
  rwa [heq] at hImg

theorem physicalRayCut_measurable (hs : H.GoodSphere R) :
    Measurable (H.physicalRayCut x₀ hR time) :=
  measurable_rationalRayCut _ (fun _ => admittedRay_fiber_measurable hs)

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.admittedRay_endpoint_sheet
#print axioms EMClassification.ClassificationInput.raySheet_measurable
#print axioms EMClassification.ClassificationInput.admittedRay_fiber_measurable
#print axioms EMClassification.ClassificationInput.physicalRayCut_measurable
