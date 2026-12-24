import TOD6_HORIZON_ACTUAL_GENUINE_PHASE_CHART_READ_OPEN

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Genuine directions separate even over the same physical point.
If the base points agree, both directions lie in one original chart;
one takes disjoint opens there and reads them on the actual room. -/
theorem ClassificationInput.original_horizon_phase_t2
    (H : ClassificationInput (M:=M) (S:=S)) : T2Space (OriginalHorizonPhase M) := by
  constructor
  intro x y hxy
  by_cases h : x.raw.1 = y.raw.1
  · let p := x.raw.1
    have hx : x.raw.1 ∈ (extChartAt STModel p).source := mem_extChartAt_source p
    have hy : y.raw.1 ∈ (extChartAt STModel p).source := h ▸ hx
    have hz : phaseIn p x.raw ≠ phaseIn p y.raw := by
      intro he
      apply hxy
      have hRaw : x.raw = y.raw := ((phaseOut_in p hx).symm.trans
        (congrArg (phaseOut p) he)).trans (phaseOut_in p hy)
      cases x
      cases y
      cases hRaw
      rfl
    obtain ⟨U,V,hU,hV,hxU,hyV,hUV⟩ := t2_separation hz
    let A := {z : OriginalHorizonPhase M | z.raw.1 ∈ (extChartAt STModel p).source ∧ phaseIn p z.raw ∈ U}
    let B := {z : OriginalHorizonPhase M | z.raw.1 ∈ (extChartAt STModel p).source ∧ phaseIn p z.raw ∈ V}
    refine ⟨A,B,H.original_horizon_phase_chart_read_open p U hU,
      H.original_horizon_phase_chart_read_open p V hV,⟨hx,hxU⟩,⟨hy,hyV⟩,?_⟩
    exact Set.disjoint_left.mpr (fun _ hA hB => Set.disjoint_left.mp hUV hA.2 hB.2)
  · obtain ⟨U,V,hU,hV,hxU,hyV,hUV⟩ := t2_separation h
    let f : OriginalHorizonPhase M → M := fun z => z.raw.1
    have hf : Continuous f := original_horizon_phase_base_continuous
    refine ⟨f ⁻¹' U,f ⁻¹' V,hU.preimage hf,hV.preimage hf,hxU,hyV,?_⟩
    exact Set.disjoint_left.mpr (fun _ hU' hV' => Set.disjoint_left.mp hUV hU' hV')

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_horizon_phase_t2
