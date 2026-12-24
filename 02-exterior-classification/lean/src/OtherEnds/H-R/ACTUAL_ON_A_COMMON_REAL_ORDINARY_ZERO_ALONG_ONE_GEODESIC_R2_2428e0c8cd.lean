import TOD6_OTHER_END_ACTUAL_ALL_INTRINSIC_COMPONENTS_OF_THE_GENUINE_TUBE_METRIC_AT_ANY_REAL_ORIGINAL_TIME_ARE_SIMULTANEOUSLY_THE_SAME_RESTARTED_ZERO_TIME_COMPONENTS_ON_ONE_COMMON_THREE_PARAMETER_WIDTH
import TOD6_OTHER_END_ACTUAL_THE_SECOND_STAGE_NULL_AFFINE_FLIGHTS_AND_THE_ALL_TIME_TRUE_TUBE_ATLAS_GIVE_ONE_OPEN_THREE_PARAMETER_DISK_WHERE_THE_INTRINSIC_RADIAL_RADIAL_SLOT_IS_IDENTICALLY_ZERO_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]



def ClassificationInput.OwnsIntrinsicOpenRadialNullGerms
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel):Prop:=
  ∃ δ>0,∀ z:P,∀ q:OriginalGeneratorTubeParameters,‖(q.1,q.2.1)‖<δ →
    let Ψ:=H.originalMarkedOrbitTube (γ z) L W (E z)
    let n:OriginalGeneratorTubeParameters:=(1,(0,0))
    (fun v => H.originalIntrinsicTwoSlot Ψ v n n)=ᶠ[𝓝 q] 0

theorem ClassificationInput.other_end_actual_in_the_genuine_original_four_parameter_tube_the_intrinsic_radial_radial_metric_has_a_full_spacetime_zero_germ_at_every_real_generator_time
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (hγ:∀ z:P,Continuous (γ z)) (L W:(q:M)→TVec q)
    (E:P→Fin 2→ℝ→SpaceTimeModel) (σ:P→ℝ→P)
    (hR:∀ z:P,∀ s:ℝ,γ z s=γ (σ z s) 0 ∧ ∀ i:Fin 2,E z i s=E (σ z s) i 0)
    (hDyn:∀ z:P,∀ j:M,∀ s:ℝ,γ z s∈(extChartAt STModel j).source →
      let Z:=writtenOriginalMarkedFrame (γ z) L (E z) j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
      HasDerivAt Z (G (Z s)) s ∧ ContDiffAt ℝ ∞ G (Z s))
    (hA:H.OwnsActualAllTimeOriginalTubeAtlas γ L W E)
    (hF:H.OwnsActualSecondStageRadialFlights γ L W E) (hN:H.OwnsTrueOriginalTransverseAtAllMarkedTimes γ L W E):
    H.OwnsIntrinsicOpenRadialNullGerms γ L W E := by
  obtain ⟨δ,hδ,hZero⟩:=H.other_end_actual_a_uniform_open_three_parameter_marked_disk_has_the_intrinsic_radial_radial_slot_identically_zero_from_its_own_null_flights γ L W E hF hA hN
  obtain ⟨η,hη,hReg⟩:=H.other_end_actual_all_intrinsic_metric_pairs_of_the_physical_tube_at_every_real_time_equal_the_exact_same_restarted_mark_on_one_width γ hγ L W E σ hR hDyn hA
  let μ:=min δ η
  have hm:0<μ:=lt_min hδ hη
  refine ⟨μ,hm,?_⟩
  intro z q hq
  let Ψ:=H.originalMarkedOrbitTube (γ z) L W (E z)
  let n:OriginalGeneratorTubeParameters:=(1,(0,0))
  let W₀:=fun x:OriginalGeneratorTubeParameters => (x.1,x.2.1)
  have hW:Continuous W₀:=continuous_fst.prodMk continuous_snd.fst
  have hs:∀ᶠ x in 𝓝 q,‖W₀ x‖<μ:=hW.norm.continuousAt.eventually (Iio_mem_nhds hq)
  filter_upwards [hs] with x hx
  have he:=hReg z x.2.2 (W₀ x) (hx.trans_le (min_le_right _ _)) n n
  have hz:=hZero (W₀ x) (hx.trans_le (min_le_left _ _)) (σ z x.2.2)
  exact he.trans hz
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_in_the_genuine_original_four_parameter_tube_the_intrinsic_radial_radial_metric_has_a_full_spacetime_zero_germ_at_every_real_generator_time
