import TOD6_OTHER_END_ACTUAL_ALL_FOUR_COLUMNS_OF_THE_ORIGINAL_TUBE_DIFFERENTIAL_ARE_ONE_SMOOTH_VARIABLE_TEST_DIRECTION_JET_OF_THE_WRITTEN_DOUBLE_EXPONENTIAL_AND_NATIVE_FRAME_VELOCITY_R2
import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_CHART_RECONSTRUCTION_OF_THE_WRITTEN_MARKED_FRAME_RETURNS_THE_VERY_SAME_PHYSICAL_DOUBLE_EXPONENTIAL_AT_ALL_LAUNCHES_AND_TRANSVERSE_HEIGHTS_R3
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A different incoming label can be tested anywhere in the same original
chart room. One differentiates its own physical time orbit, not the label,
and the ambient written Ψ is read exactly at this displaced launch. -/
theorem ClassificationInput.other_end_actual_arbitrary_displaced_marked_orbit_column_agrees_with_the_original_full_tube_differential_on_its_source
    (H:ClassificationInput (M:=M) (S:=S)) (j:M) (γ:ℝ→M) (hγ:Continuous γ)
    (L W:(q:M)→TVec q) (E:Fin 2→ℝ→SpaceTimeModel) (q:ℝ×((ℝ×ℝ)×ℝ))
    (hs:γ q.2.2∈(extChartAt STModel j).source) :
    let e:=extChartAt STModel j
    let Z:=writtenOriginalMarkedFrame γ L E j
    let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun p:M => -(H.g p (W p))) j)
    let B:=e ∘ H.originalChartDoubleExponentialFromMarkedState j W
    let u:=(q.1,(q.2.1,Z q.2.2))
    HasDerivAt Z (G (Z q.2.2)) q.2.2 → DifferentiableAt ℝ B u →
      HasFDerivAt (e ∘ H.originalMarkedOrbitTube γ L W E) ((fderiv ℝ B u).comp (genuineFourColumnMarkedInput (G (Z q.2.2)))) q := by
  dsimp only
  intro hZ hB
  let e:=extChartAt STModel j
  let Z:=writtenOriginalMarkedFrame γ L E j
  let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun p:M => -(H.g p (W p))) j)
  let B:=e ∘ H.originalChartDoubleExponentialFromMarkedState j W
  have hD:=actual_full_four_column_derivative_of_a_native_orbit_tube_in_one_original_written_chart B G Z q hZ hB
  have hS:∀ᶠ y:ℝ×((ℝ×ℝ)×ℝ) in 𝓝 q,γ y.2.2∈e.source:=
    (hγ.comp continuous_snd.snd).continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source j).mem_nhds hs)
  apply hD.congr_of_eventuallyEq
  filter_upwards [hS] with y hy
  exact congrArg e (H.other_end_original_written_and_physical_marked_tubes_agree_on_every_chart_of_the_real_frame j γ L W E y.2.2 hy y.2.1 y.1).symm

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_arbitrary_displaced_marked_orbit_column_agrees_with_the_original_full_tube_differential_on_its_source
