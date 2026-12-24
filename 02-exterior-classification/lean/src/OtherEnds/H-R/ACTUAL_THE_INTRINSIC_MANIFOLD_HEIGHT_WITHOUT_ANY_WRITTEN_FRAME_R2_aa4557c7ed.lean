import TOD6_OTHER_END_ACTUAL_THE_FIRST_EXPONENTIAL_DISK_CURVE_AND_ITS_PARALLEL_RADIAL_GENERATOR_RESTART_AT_THE_IDENTICAL_PHYSICAL_MARKED_STATE_FOR_EVERY_LAUNCH_WITH_ONE_TIME_GERM
import TOD6_OTHER_END_ACTUAL_IN_ANY_GENUINE_ORIGINAL_CHART_ROOM_THE_ACTUAL_PULLBACK_METRIC_ON_TWO_TUBE_COLUMNS_EQUALS_THE_SAME_INTRINSIC_SPACETIME_METRIC_ON_THE_TWO_PHYSICAL_MANIFOLD_DERIVATIVES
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

theorem ClassificationInput.other_end_actual_the_zero_height_intrinsic_radial_column_of_the_genuine_second_exponential_is_its_original_canonical_transverse_at_the_same_disk_point
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (γ:ℝ→M) (L W:(b:M)→TVec b)
    (E:Fin 2→ℝ→SpaceTimeModel) (a:ℝ×ℝ) (s:ℝ):
    let Ψ:=H.originalMarkedOrbitTube γ L W E
    let x:OriginalGeneratorTubeParameters:=(0,(a,s))
    let F:=H.originalMarkedOrbitDisk γ E a
    let N:=H.originalMarkedOrbitTransverse γ L W E (a,s)
    let n:OriginalGeneratorTubeParameters:=(1,(0,0))
    (∀ᶠ v in 𝓝 x,Ψ v∈(extChartAt STModel p).source) →
    DifferentiableAt ℝ ((extChartAt STModel p) ∘ Ψ) x →
      Ψ x=F s ∧ (show SpaceTimeModel from mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ x n)=N:=by
  dsimp only
  intro hS hD
  let Ψ:=H.originalMarkedOrbitTube γ L W E
  let x:OriginalGeneratorTubeParameters:=(0,(a,s))
  let F:=H.originalMarkedOrbitDisk γ E a
  let N:=H.originalMarkedOrbitTransverse γ L W E (a,s)
  let e:=extChartAt STModel p
  let n:OriginalGeneratorTubeParameters:=(1,(0,0))
  let V:SpaceTimeModel:=mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ x n
  have hx:Ψ x=F s:=H.original_marked_orbit_tube_at_zero_height_is_always_its_actual_first_exponential_disk γ L W E a s
  have hs:Ψ x∈e.source:=hS.self_of_nhds
  have hF:F s∈e.source:=(congrArg (fun v:M=>v∈e.source) hx).mp hs
  have hf:MDifferentiableAt 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ x:=(H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives p Ψ x n n hS hD).1
  have he:MDifferentiableAt STModel STModel e (Ψ x):=mdifferentiableAt_extChartAt (I:=STModel) (x:=p) (by simpa only [e,extChartAt_source] using hs)
  have read:fderiv ℝ (e ∘ Ψ) x n=chartForward p (Ψ x) V:=by
    rw [←mfderiv_eq_fderiv,mfderiv_comp x he hf];rfl
  have col:=H.other_end_actual_second_exponential_at_each_zero_height_point_reads_its_native_transverse_and_the_unmoved_first_disk_time_column p γ L W E a s hF hD
  have heq:chartForward p (F s) V=chartForward p (F s) N:=by
    have heq':chartForward p (Ψ x) V=chartForward p (F s) N:=read.symm.trans col.2.1
    exact (congrArg (fun b:M => chartForward p b V) hx).symm.trans heq'
  have hL:=congrArg (chartBackward p (F s)) heq
  exact ⟨hx,(chartBackward_forward p (F s) hF V).symm.trans (hL.trans (chartBackward_forward p (F s) hF N))⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_zero_height_intrinsic_radial_column_of_the_genuine_second_exponential_is_its_original_canonical_transverse_at_the_same_disk_point
