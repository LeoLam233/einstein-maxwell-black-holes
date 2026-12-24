import RAY_ACTUAL_CUT_BOREL_R3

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
    {R : ℝ} {hR : H.R < R} {time : ℝ}
variable [MeasurableSpace M] [BorelSpace M]

theorem other_end_actual_admitted_ray_parameter_graph_measurable (hs : H.GoodSphere R) :
    MeasurableSet {b : ℝ × ActualEndUnitSphere | H.admittedRay x₀ hR time b.2 b.1} := by
  classical
  let A : Set (ℝ × ActualEndUnitSphere) := {b | H.admittedRay x₀ hR time b.2 b.1}
  change MeasurableSet A
  apply measurableSet_from_local_basis (isBasis_countableBasis _) (countable_countableBasis _)
  intro a ha
  obtain ⟨E,htime,hlabel,k,f,h⟩ := ha
  obtain ⟨p,F,hF,_,hnear⟩ := h.hasBeamIn hs
  rw [hlabel,htime] at hnear
  have hF' : ContDiffAt ℝ (1+1) F (a.1,a.2.val) := hlabel ▸ hF
  let j : ℝ × ActualEndUnitSphere → ℝ × SpaceModel := fun b => (b.1,b.2.val)
  have hj : Continuous j := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hj' : Tendsto j (𝓝 a) (𝓝 (a.1,a.2.val)) := hj.continuousAt.tendsto
  have hPos : ∀ᶠ b : ℝ × ActualEndUnitSphere in 𝓝 a, 0 < b.1 :=
    continuous_fst.continuousAt.tendsto (Ioi_mem_nhds h.pos)
  have hloc : {b : ℝ × ActualEndUnitSphere | ContDiffAt ℝ (1+1) F (b.1,b.2.val) ∧
      (F (b.1,b.2.val)).1 ∈ (extChartAt STModel p).target ∧
      H.FlightIn H.outside b.1 (phaseOut p (F (b.1,b.2.val))) (H.sphereState time R b.2) ∧ (0 < b.1)} ∈ 𝓝 a := by
    filter_upwards [hj'.eventually (hF'.eventually (by simp)), hj'.eventually hnear,hPos] with b hb hB hp
    exact ⟨hb,(hB b.2.property).1,(hB b.2.property).2,hp⟩
  obtain ⟨U,hU,hopen,haU⟩ := mem_nhds_iff.mp hloc
  let X : ℝ × ActualEndUnitSphere → M := fun b => (phaseOut p (F (b.1,b.2.val))).1
  have hfData (b : ℝ × ActualEndUnitSphere) (hb : b ∈ U) :
      H.sphereRayEndpoint R time b = X b :=
    congrArg Prod.fst (pastPhase_eq (a:=(b.1,H.sphereState time R b.2)) (hU hb).2.2.1.forget)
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
      exact ⟨hb.1,(hU hb.1).2.2.1.admitted_at_boundary hs (hU hb.1).2.2.2 hb.2⟩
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

end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_admitted_ray_parameter_graph_measurable
