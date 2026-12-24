import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_CHART_RECONSTRUCTION_OF_THE_WRITTEN_MARKED_FRAME_RETURNS_THE_VERY_SAME_PHYSICAL_DOUBLE_EXPONENTIAL_AT_ALL_LAUNCHES_AND_TRANSVERSE_HEIGHTS_R3
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_genuine_frame_input_gives_the_original_written_double_exponential_and_source_germ_without_chart_normalization_hypotheses
    (H:ClassificationInput (M:=M) (S:=S)) (j:M) (γ:ℝ→M)
    (L W:(p:M)→TVec p) (E:Fin 2→ℝ→SpaceTimeModel) (s:ℝ) (hs:γ s∈(extChartAt STModel j).source)
    (hW:∀ u∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime W j) u)
    (hPair:H.g (γ s) (L (γ s)) (W (γ s))≠0)
    (hGram:horizonScreenGramDet (H.g (γ s)) (E 0 s) (E 1 s)≠0) :
    let e:=extChartAt STModel j
    let Y:=H.originalChartDoubleExponentialFromMarkedState j W
    let x:=writtenOriginalMarkedFrame γ L E j s
    (0,(0,x))∈interior (Y ⁻¹' e.source) ∧ ContDiffAt ℝ ∞ (e ∘ Y) (0,(0,x)) := by
  let e:=extChartAt STModel j
  let x:=writtenOriginalMarkedFrame γ L E j s
  have hb:e.symm x.1.1=γ s:=e.left_inv hs
  have hp:H.g (e.symm x.1.1) (chartBackward j (e.symm x.1.1) x.1.2) (W (e.symm x.1.1))≠0:=by
    rw [hb]
    exact (congrArg (fun v:SpaceTimeModel => H.g (γ s) v (W (γ s))) (chartBackward_forward j (γ s) hs (L (γ s)))).trans_ne hPair
  have hD:horizonScreenGramDet (H.g (e.symm x.1.1)) (chartBackward j (e.symm x.1.1) x.2.1) (chartBackward j (e.symm x.1.1) x.2.2)≠0:=by
    rw [hb]
    exact (congrArg₂ (horizonScreenGramDet (H.g (γ s))) (chartBackward_forward j (γ s) hs (E 0 s)) (chartBackward_forward j (γ s) hs (E 1 s))).trans_ne hGram
  have h:=H.other_end_actual_true_two_stage_tube_is_smooth_in_the_open_written_ambient_frame_state_with_its_own_original_metric j x W (e.map_source hs) hW hp hD
  exact ⟨mem_interior_iff_mem_nhds.mpr (h.2.1.mono fun _ hv => hv.2),h.2.2.1⟩

theorem ClassificationInput.other_end_actual_every_physical_launch_in_the_true_marked_chart_room_has_its_C2_tube_and_its_own_source_neighborhood
    (H:ClassificationInput (M:=M) (S:=S)) (j:M) (γ:ℝ→M) (hγ:Continuous γ)
    (L W:(p:M)→TVec p) (E:Fin 2→ℝ→SpaceTimeModel) (q:ℝ×((ℝ×ℝ)×ℝ))
    (hs:γ q.2.2∈(extChartAt STModel j).source) :
    let e:=extChartAt STModel j
    let Y:=H.originalChartDoubleExponentialFromMarkedState j W
    let Z:=writtenOriginalMarkedFrame γ L E j
    let u:=(q.1,(q.2.1,Z q.2.2))
    u∈interior (Y ⁻¹' e.source) → ContDiffAt ℝ (1+1) (e ∘ Y) u → ContDiffAt ℝ (1+1) Z q.2.2 →
      (∀ᶠ v in 𝓝 q,H.originalMarkedOrbitTube γ L W E v∈e.source) ∧
      ContDiffAt ℝ (1+1) (e ∘ H.originalMarkedOrbitTube γ L W E) q := by
  dsimp only
  intro hRoom hB hZ
  let e:=extChartAt STModel j
  let Y:=H.originalChartDoubleExponentialFromMarkedState j W
  let Z:=writtenOriginalMarkedFrame γ L E j
  let I:=fun v:ℝ×((ℝ×ℝ)×ℝ) => (v.1,(v.2.1,Z v.2.2))
  have hI:ContDiffAt ℝ (1+1) I q:=contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
    (hZ.comp (f:=fun v:ℝ×((ℝ×ℝ)×ℝ) => v.2.2) q contDiffAt_snd.snd))
  have hS:∀ᶠ v:ℝ×((ℝ×ℝ)×ℝ) in 𝓝 q,γ v.2.2∈e.source:=
    (hγ.comp continuous_snd.snd).continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source j).mem_nhds hs)
  have hEq:∀ᶠ v in 𝓝 q,H.originalMarkedOrbitTube γ L W E v=Y (I v):=
    hS.mono fun v hv => (H.other_end_original_written_and_physical_marked_tubes_agree_on_every_chart_of_the_real_frame j γ L W E v.2.2 hv v.2.1 v.1).symm
  have hValid:∀ᶠ v in 𝓝 q,Y (I v)∈e.source:=hI.continuousAt.tendsto.eventually (mem_interior_iff_mem_nhds.mp hRoom)
  refine ⟨?_,(hB.comp (f:=I) q hI).congr_of_eventuallyEq (hEq.mono fun _ h => congrArg e h)⟩
  filter_upwards [hValid,hEq] with v hv he
  exact he ▸ hv

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_genuine_frame_input_gives_the_original_written_double_exponential_and_source_germ_without_chart_normalization_hypotheses
#print axioms EMClassification.ClassificationInput.other_end_actual_every_physical_launch_in_the_true_marked_chart_room_has_its_C2_tube_and_its_own_source_neighborhood
