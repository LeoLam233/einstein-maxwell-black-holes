import TOD6_OTHER_END_ACTUAL_THE_BASE_MAP_OF_THE_RAW_COMPACT_ORDINARY_UNIT_PHASE_SET_IS_A_CLOSED_EMBEDDING_BECAUSE_THE_SINGLE_PHYSICAL_GENERATOR_AND_ITS_UNIT_AUXILIARY_NORM_RECOVER_THE_ORIGINAL_MARK_R2
import TOD6_HORIZON_ACTUAL_GENUINE_PHASE_LOCAL_CONTINUITY_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5600
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
theorem other_end_actual_physical_vector_read_continuously_in_each_current_chart_is_a_continuous_native_tangent_phase
    (β:ℝ→M) (v:ℝ→SpaceTimeModel) (hb:Continuous β)
    (hu:∀ t:ℝ,ContinuousAt (fun s:ℝ => chartForward (β t) (β s) (v s)) t):
    Continuous (fun t:ℝ => (⟨(β t,v t)⟩:OriginalHorizonPhase M)):=by
  apply continuous_iff_continuousAt.mpr
  intro t
  let p:=β t
  let e:=extChartAt STModel p
  let B:=fun s:ℝ => (⟨(β s,v s)⟩:OriginalHorizonPhase M)
  let X:=fun s:ℝ => ClassificationInput.phaseIn p (B s).raw
  have hs:β t∈e.source:=mem_extChartAt_source _
  have hb':ContinuousAt (e ∘ β) t:=
    ((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hs)).comp hb.continuousAt
  have hx:ContinuousAt X t:=hb'.prodMk (hu t)
  have hw:=original_horizon_phase_chart_write_continuousAt p (X t) (e.map_source hs)
  apply (hw.comp (f:=X) hx).congr_of_eventuallyEq
  filter_upwards [hb.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hs)] with s hS
  have hh:ClassificationInput.phaseOut p (X s)=(B s).raw:=ClassificationInput.phaseOut_in p hS
  exact (congrArg OriginalHorizonPhase.mk hh).symm

/-- Individual returned marked curves are continuous in the original
compact bundle; no joint continuity of a choice over all initial marks. -/
theorem ClassificationInput.other_end_actual_the_returned_raw_phase_and_two_original_screen_marks_are_continuous_along_each_complete_own_orbit
    [T2Space M] (H:ClassificationInput (M:=M) (S:=S)) (O:(q:M)→TVec q) (D:Set M)
    (A:Set (OriginalHorizonPhase M)) (hA:IsCompact A) (hU:A⊆H.originalAuxUnitNullPhysicalPhase O D)
    (L W:(q:M)→TVec q) (a:A→ℝ) (hL:∀ x:A,0<a x ∧ L x.val.raw.1=a x • x.val.raw.2) :
    let C:Set (A×(OriginalHorizonPhase M×OriginalHorizonPhase M)) :=
      {z | z.2∈H.originalMarkedTwoScreenFiber z.1.val.raw.1 z.1.val.raw.2 (W z.1.val.raw.1)}
    ∀ (σ:ℝ→C) (γ:ℝ→M) (E:Fin 2→ℝ→SpaceTimeModel),Continuous γ →
      (∀ t:ℝ,γ t=(σ t).val.1.val.raw.1 ∧ E 0 t=(σ t).val.2.1.raw.2 ∧ E 1 t=(σ t).val.2.2.raw.2) →
      (∀ t:ℝ,ContinuousAt (writtenOriginalMarkedFrame γ L E (γ t)) t) → Continuous σ := by
  dsimp only
  intro σ γ E hγ hP hZ
  let m:=fun t:ℝ => (σ t).val.1
  let u:=fun t:ℝ => (σ t).val.2.1
  let v:=fun t:ℝ => (σ t).val.2.2
  have hEmb:=H.other_end_actual_compact_ordinary_unit_phase_base_is_a_closed_embedding_from_its_own_positive_normalization O D A hA hU L a hL
  have hm:Continuous m:=hEmb.isEmbedding.isInducing.continuous_iff.mpr (hγ.congr (fun t => (hP t).1))
  have hU':Continuous (fun t:ℝ => (⟨(γ t,E 0 t)⟩:OriginalHorizonPhase M)):=
    other_end_actual_physical_vector_read_continuously_in_each_current_chart_is_a_continuous_native_tangent_phase γ (E 0) hγ (fun t => (hZ t).snd.fst)
  have hV':Continuous (fun t:ℝ => (⟨(γ t,E 1 t)⟩:OriginalHorizonPhase M)):=
    other_end_actual_physical_vector_read_continuously_in_each_current_chart_is_a_continuous_native_tangent_phase γ (E 1) hγ (fun t => (hZ t).snd.snd)
  have hu:Continuous u:=hU'.congr (fun t => congrArg OriginalHorizonPhase.mk (Prod.ext ((hP t).1.trans (σ t).property.1.symm) (hP t).2.1))
  have hv:Continuous v:=hV'.congr (fun t => congrArg OriginalHorizonPhase.mk (Prod.ext ((hP t).1.trans (σ t).property.2.1.symm) (hP t).2.2))
  exact continuous_induced_rng.mpr (hm.prodMk (hu.prodMk hv))
end
end EMClassification
#print axioms EMClassification.other_end_actual_physical_vector_read_continuously_in_each_current_chart_is_a_continuous_native_tangent_phase
#print axioms EMClassification.ClassificationInput.other_end_actual_the_returned_raw_phase_and_two_original_screen_marks_are_continuous_along_each_complete_own_orbit
