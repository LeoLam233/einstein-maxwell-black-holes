import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_NATIVE_TWO_STAGE_TUBE_DEPENDS_CONTINUOUSLY_ON_ITS_ROUGH_MARK_ALONG_THE_ZERO_HEIGHT_AND_ZERO_SCREEN_SECTION_IN_THE_ORIGINAL_PHYSICAL_TOPOLOGY
import TOD6_OTHER_END_ACTUAL_A_CONTINUOUS_ROUGH_FAMILY_OF_GENUINE_MARKED_CLOCKS_AND_TWO_PHYSICAL_SCREENS_HAS_CONTINUOUS_TANGENT_PHASES_AND_CONTINUOUS_WRITTEN_STATES_IN_EVERY_OVERLAPPING_ORIGINAL_CHART
import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_COMMON_LAUNCH_RADIUS_R2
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

def ClassificationInput.OwnsJointPhysicalMarkedTubeContinuity
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] (γ:P→ℝ→M) (L W:(p:M)→TVec p)
    (E:P→Fin 2→ℝ→SpaceTimeModel):Prop:=
  let Φ:=fun z:(ℝ×(ℝ×ℝ))×P => H.originalMarkedOrbitTube (γ z.2) L W (E z.2) (z.1.1,(z.1.2,0))
  ∃ δ>0,∀ w:ℝ×(ℝ×ℝ),‖w‖<δ → ∀ y:P,ContinuousAt Φ (w,y)

theorem ClassificationInput.other_end_actual_rough_marked_tube_is_jointly_continuous_at_every_offset_inside_one_common_open_radius_in_the_real_spacetime
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P]
    (γ:P→ℝ→M) (hb:Continuous (fun z:P => γ z 0)) (L W:(p:M)→TVec p) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hW:∀ p:M,∀ t∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime W p) t)
    (hPair:∀ x:P,let b:=γ x 0;H.g b (L b) (W b)≠0)
    (hSc:∀ x:P,let b:=γ x 0;LightScreen (H.g b) (L b) (E x 0 0) (E x 1 0))
    (hSt:∀ x:P,ContinuousAt (fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) (γ x 0) 0) x):
    H.OwnsJointPhysicalMarkedTubeContinuity γ L W E:=by
  let b:=fun z:P => γ z 0
  let Φ:=fun z:(ℝ×(ℝ×ℝ))×P => H.originalMarkedOrbitTube (γ z.2) L W (E z.2) (z.1.1,(z.1.2,0))
  let D: Set ((ℝ×(ℝ×ℝ))×P):={t|ContinuousAt Φ t}
  have Hloc(x:P):((0:ℝ×(ℝ×ℝ)),x)∈interior D:=by
    let p:=b x
    let e:=extChartAt STModel p
    let Z:=fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) p 0
    let z₀:((ℝ×(ℝ×ℝ))×P):=(0,x)
    let A:=fun t:(ℝ×(ℝ×ℝ))×P => ((t.1.1,(t.1.2,Z t.2)):NativeMarkedSlotState)
    let Y:=H.originalChartDoubleExponentialFromMarkedState p W
    have hs:b x∈e.source:=mem_extChartAt_source _
    have hg:horizonScreenGramDet (H.g p) (E x 0 0) (E x 1 0)≠0:=
      (congrArg₂ (·-·) (congrArg₂ (·*·) (hSc x).XX (hSc x).YY) (congrArg (fun r:ℝ => r^2) (hSc x).XY)).trans_ne (by norm_num)
    obtain ⟨hIn,hD⟩:=H.other_end_actual_genuine_frame_input_gives_the_original_written_double_exponential_and_source_germ_without_chart_normalization_hypotheses
      p (γ x) L W (E x) 0 hs (hW p) (hPair x) hg
    have hRead(t:(ℝ×(ℝ×ℝ))×P)(ht:b t.2∈e.source):ContinuousAt A t:=
      continuous_fst.fst.continuousAt.prodMk (continuous_fst.snd.continuousAt.prodMk
        (ContinuousAt.comp (g:=Z) (f:=Prod.snd)
          (H.other_end_actual_every_initial_marked_state_is_continuously_read_in_every_overlapping_original_chart_not_only_at_its_own_center γ L E hb hSt t.2 p ht)
          (continuous_snd.continuousAt (x:=t))))
    have hRoom:A z₀∈interior (Y ⁻¹' e.source):=hIn
    have hBase:ContDiffAt ℝ (1+1) (e ∘ Y) (A z₀):=hD.of_le (by simp)
    have hLoc(t:(ℝ×(ℝ×ℝ))×P)(ht:b t.2∈e.source):
        ∀ᶠ v:(ℝ×(ℝ×ℝ))×P in 𝓝 t,b v.2∈e.source:=
      (hb.comp continuous_snd).continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds ht)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hLoc z₀ hs,(hRead z₀ hs).preimage_mem_nhds (isOpen_interior.mem_nhds hRoom),
      (hRead z₀ hs).tendsto.eventually (hBase.eventually (by norm_num))] with t ht hR hY
    have hTarget:Y (A t)∈e.source:=(show A t∈Y ⁻¹' e.source from interior_subset hR)
    have hInv:ContinuousAt e.symm (e (Y (A t))):=(continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source hTarget))
    have hPhys:ContinuousAt Y (A t):=by
      apply (hInv.comp (f:=e ∘ Y) hY.continuousAt).congr_of_eventuallyEq
      filter_upwards [mem_interior_iff_mem_nhds.mp hR] with u hu using (e.left_inv hu).symm
    have hEq:Φ=ᶠ[𝓝 t] Y ∘ A:=by
      filter_upwards [hLoc t ht] with u hu
      exact (H.other_end_original_written_and_physical_marked_tubes_agree_on_every_chart_of_the_real_frame p (γ u.2) L W (E u.2) 0 hu u.1.2 u.1.1).symm
    exact (hPhys.comp (f:=A) (hRead t ht)).congr_of_eventuallyEq hEq
  obtain ⟨δ,hδ,h⟩:=horizon_generator_compact_frame_common_open_radius (interior D) isOpen_interior Hloc
  exact ⟨δ,hδ,fun w hw y=>(show (w,y)∈D from interior_subset (h w hw y))⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_rough_marked_tube_is_jointly_continuous_at_every_offset_inside_one_common_open_radius_in_the_real_spacetime
