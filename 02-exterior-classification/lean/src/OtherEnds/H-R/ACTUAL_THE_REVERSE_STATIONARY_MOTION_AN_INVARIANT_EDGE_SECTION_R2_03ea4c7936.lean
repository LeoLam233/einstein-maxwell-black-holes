import TOD6_OTHER_END_ACTUAL_EVERY_FINITE_CHAIN_OF_GENUINE_NONNULL_ORIGINAL_HORIZON_ARCS_TRANSPORTS_IN_BOTH_TIME_DIRECTIONS_UNDER_THE_TRUE_STATIONARY_FLOW_WITHOUT_LOSING_A_NONZERO_VELOCITY_R2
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

theorem ClassificationInput.every_one_sheet_path_reading_the_actual_projected_stationary_motion_locally_has_its_backward_shifted_section_events_all_on_the_same_finite_chain_of_true_null_generators
    (H:ClassificationInput (M:=M) (S:=S)) {I:Type*} [TopologicalSpace I] [PreconnectedSpace I]
    (q:I→M) (s:I→ℝ) (qc:Continuous q) (sc:Continuous s) (faces:∀i,q i∈H.HplusClosed)
    (projected:∀i,∃A:OriginalActualOrdinaryNullLeafRoom H (q i),
      ∀ᶠ j in 𝓝 i,(A.read (q j)).2.1=(A.read (H.flow.eval (s j-s i) (q i))).2.1):
    ∀i j:I,OriginalTrueOrdinaryGeneratorChain H (H.flow.eval (-(s i)) (q i)) (H.flow.eval (-(s j)) (q j)):=by
  let Z:=fun i:I=>H.flow.eval (-(s i)) (q i)
  have near(i:I):∀ᶠ j in 𝓝 i,OriginalTrueOrdinaryGeneratorChain H (Z i) (Z j):=by
    obtain ⟨A,eq⟩:=projected i
    obtain ⟨O,op,mem,_,pair⟩:=A.two_sufficiently_nearby_real_horizon_events_with_equal_angular_readings_are_the_actual_endpoints_of_one_and_the_same_nonstationary_native_null_generator_segment
    let F:=fun j:I=>H.flow.eval (s j-s i) (q i)
    have fc:Continuous F:=H.flow_smooth.continuous.comp ((sc.sub continuous_const).prodMk continuous_const)
    have f0:F i=q i:=by change H.flow.eval (s i-s i) (q i)=q i;rw [sub_self,H.flow.zero]
    have fm:F i∈O:=by rw [f0];exact mem
    filter_upwards [eq,(qc.tendsto i).eventually (op.mem_nhds mem),(fc.tendsto i).eventually (op.mem_nhds fm)] with j ej jq jf
    obtain ⟨lo,hi,arc⟩:=pair (F j) jf (q j) jq (H.actual_Hplus_closed_stationary (s j-s i) (faces i)) (faces j) ej.symm
    let c:=fun t:ℝ=>A.toPhysical (t,((A.read (F j)).2.1,0))
    let u:=(A.read (F j)).1
    let v:=(A.read (q j)).1
    have segment:OriginalTrueOrdinaryGeneratorChain H (c u) (c v):=by
      apply OriginalTrueOrdinaryGeneratorChain.segment c u v
      intro t ht
      obtain ⟨_,ok,_,smooth,nz,iso⟩:=arc t ht
      exact ⟨ok,smooth,nz,iso⟩
    change c u=F j at lo
    change c v=q j at hi
    rw [lo,hi] at segment
    have g:=H.every_true_fixed_stationary_translation_transports_the_entire_finite_chain_of_original_nonzero_null_segments_with_the_same_original_physical_metric (-(s j)) segment
    have read:H.flow.eval (-(s j)) (F j)=Z i:=by
      change H.flow.eval (-(s j)) (H.flow.eval (s j-s i) (q i))=H.flow.eval (-(s i)) (q i)
      rw [←H.flow.add]
      rw [show -(s j)+(s j-s i)= -(s i) by ring]
    rw [read] at g
    exact g
  intro i j
  let V:Set I:={k|OriginalTrueOrdinaryGeneratorChain H (Z i) (Z k)}
  have op:IsOpen V:=by
    rw [isOpen_iff_mem_nhds]
    intro a ea
    exact (near a).mono (fun _ ab=>OriginalTrueOrdinaryGeneratorChain.append ea ab)
  have cl:IsOpen Vᶜ:=by
    rw [isOpen_iff_mem_nhds]
    intro a ea
    exact (near a).mono (fun _ ab eb=>ea (OriginalTrueOrdinaryGeneratorChain.append eb ab.reverse))
  have all:V=Set.univ:=(show IsClopen V from ⟨isOpen_compl_iff.mp cl,op⟩).eq_univ ⟨i,OriginalTrueOrdinaryGeneratorChain.stay (Z i)⟩
  have ej:j∈V:=by rw [all];exact Set.mem_univ j
  exact ej
end
end EMClassification
#print axioms EMClassification.ClassificationInput.every_one_sheet_path_reading_the_actual_projected_stationary_motion_locally_has_its_backward_shifted_section_events_all_on_the_same_finite_chain_of_true_null_generators
