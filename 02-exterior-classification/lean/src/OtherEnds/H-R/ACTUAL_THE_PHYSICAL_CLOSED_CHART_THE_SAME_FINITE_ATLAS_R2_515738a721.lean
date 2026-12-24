import TOD6_OTHER_END_ACTUAL_THE_COMPACT_MARKED_GENERATOR_ATLAS_HAS_CLOSED_PHYSICAL_OUTPUT_BUFFERS_STRICTLY_INSIDE_ITS_SAME_REAL_CHARTS_WHERE_THE_FOUR_TUBE_COLUMNS_HAVE_BOTH_UNIFORM_OPERATOR_MARGINS_R2
import TOD6_OTHER_END_ACTUAL_THE_ENTIRE_COMPACT_ORDINARY_MARKED_FRAME_FAMILY_HAS_ONE_TRUE_DOUBLE_EXPONENTIAL_SLAB_WITH_C2_CHART_NEIGHBORHOODS_AND_TWO_SIDED_PHYSICAL_JACOBIAN_BOUNDS_R2
import TOD6_OTHER_END_ACTUAL_THE_GERMS_OF_TWO_TRUE_TUBES_THROUGH_AN_IDENTICAL_PHYSICAL_MARKED_STATE_AGREE_FOR_ALL_DISPLACEMENTS_IN_ONE_COMMON_TIME_NEIGHBORHOOD_WITHOUT_A_GLOBAL_CHOICE_OF_FRAME_FLOW_R2
import TOD6_OTHER_END_ACTUAL_SINGLE_ORIGINAL_TIME_REGISTRATION_OF_THE_ENTIRE_PHYSICAL_TUBE_GERM_PRESERVES_ITS_CHART_SOURCE_C2_AND_ALL_FOUR_FRECHET_COLUMNS_AT_EVERY_DISPLACEMENT_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- All real times of every complete generator, with genuinely the same
finite physical charts, slab and Jacobian prices. No compactification of
the unbounded clock and no choice of a continuous global lifted flow. -/
theorem ClassificationInput.other_end_actual_one_native_atlas_with_closed_output_buffers_and_the_same_two_jacobian_prices_follows_every_real_time_of_the_original_marked_tube
    [T2Space M] (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    (γ:P→ℝ→M) (hγ:∀ x,Continuous (γ x)) (hb:Continuous (fun x:P => γ x 0))
    (L W:(p:M)→TVec p) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (σ:P→ℝ→P) (hReturn:∀ y:P,∀ s:ℝ,γ y s=γ (σ y s) 0 ∧ ∀ i:Fin 2,E y i s=E (σ y s) i 0)
    (hW:∀ j:M,∀ u∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime W j) u)
    (hSc:∀ x:P,let p:=γ x 0;LightScreen (H.g p) (L p) (E x 0 0) (E x 1 0))
    (hNull:∀ x:P,let p:=γ x 0;H.g p (L p) (L p)=0)
    (hPair:∀ x:P,let p:=γ x 0;H.g p (L p) (W p)≠0)
    (hF:∀ x:P,let p:=γ x 0;H.g p (L p) (H.timeDirection p)<0)
    (hState:∀ x:P,ContinuousAt (fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) (γ x 0) 0) x)
    (hDyn:∀ x:P,∀ j:M,∀ t:ℝ,γ x t∈(extChartAt STModel j).source →
      let Z:=writtenOriginalMarkedFrame (γ x) L (E x) j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t)) :
    ∃ W₀:P→Set M,(∀ x:P,IsClosed (W₀ x) ∧ W₀ x⊆(extChartAt STModel (γ x 0)).source) ∧
      ∃ I:Finset P,∃ δ a C:ℝ,0<δ ∧ 0<a ∧ 0<C ∧ ∀ w:ℝ×(ℝ×ℝ),‖w‖<δ → ∀ y:P,∀ s:ℝ,∃ x∈I,
      let e:=extChartAt STModel (γ x 0)
      let Ψ:=H.originalMarkedOrbitTube (γ y) L W (E y)
      let z:OriginalGeneratorTubeParameters:=(w.1,(w.2,s))
      (Ψ z∈W₀ x ∧ (∀ᶠ v in 𝓝 z,Ψ v∈e.source) ∧ ContDiffAt ℝ (1+1) (e ∘ Ψ) z) ∧
        ∀ v:OriginalGeneratorTubeParameters,‖v‖=1 → a≤‖fderiv ℝ (e ∘ Ψ) z v‖ ∧ ‖fderiv ℝ (e ∘ Ψ) z v‖≤C := by
  obtain ⟨W₀,hW₀,I,δ,a,C,hδ,ha,hC,hAtlas⟩:=H.other_end_actual_compact_genuine_four_column_tube_atlas_owns_closed_physical_buffers_in_its_own_charts_with_both_uniform_prices γ hγ hb L W E hW hSc hNull hPair hF hState hDyn
  refine ⟨W₀,hW₀,I,δ,a,C,hδ,ha,hC,?_⟩
  intro w hw y s
  let k:=σ y s
  let F:=H.originalMarkedOrbitTube (γ y) L W (E y)
  let G:=H.originalMarkedOrbitTube (γ k) L W (E k)
  obtain ⟨x,hx,⟨hOut,hS,hA⟩,hJ⟩:=hAtlas w hw k
  let j:=γ y s
  let e:=extChartAt STModel (γ x 0)
  have hs:γ y s∈(extChartAt STModel j).source:=mem_extChartAt_source _
  have hg:∀ᶠ u in 𝓝 (0:ℝ),∀ (r:ℝ) (b:ℝ×ℝ),F (r,(b,s+u))=G (r,(b,u)):=by
    have h:=H.other_end_actual_identical_original_marked_frames_give_one_physical_tube_germ_for_all_heights_and_all_screen_displacements
      j L W (γ y) (γ k) (hγ y) (hγ k) (E y) (E k) s 0 (hReturn y s).1 (hReturn y s).2 hs
      (hDyn y j) (fun t ht => (hDyn k j t ht).1)
    simpa only [zero_add] using h
  obtain ⟨hSrc,hC2,hEq⟩:=horizon_actual_original_time_rebase_of_one_whole_physical_tube_germ_preserves_written_source_and_jacobian
    F G e e.source s w.1 w.2 hg hS hA
  have hp:F (w.1,(w.2,s))=G (w.1,(w.2,0)):=by simpa only [add_zero] using hg.self_of_nhds w.1 w.2
  refine ⟨x,hx,⟨(congrArg (fun q:M => q∈W₀ x) hp).mpr hOut,hSrc,hC2⟩,?_⟩
  intro v hv
  exact (congrArg (fun D:OriginalGeneratorTubeParameters→L[ℝ]SpaceTimeModel => a≤‖D v‖ ∧ ‖D v‖≤C) hEq).mpr (hJ v hv)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_one_native_atlas_with_closed_output_buffers_and_the_same_two_jacobian_prices_follows_every_real_time_of_the_original_marked_tube
