import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_TWO_STAGE_EXPONENTIAL_TUBE_IS_SMOOTH_IN_THE_TRUE_ORIGINAL_GENERATOR_TIME_BOTH_SCREEN_COORDINATES_AND_TRANSVERSE_HEIGHT_ON_EACH_PHYSICAL_FRAME_ORBIT_R4
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_FIRST_SCREEN_DISK_AT_ZERO_HAS_EXACT_PHYSICAL_DERIVATIVES_EQUAL_TO_ITS_TWO_ORIGINAL_SCREEN_VECTORS_R5
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_second_exponential_at_each_zero_height_point_reads_its_native_transverse_and_the_unmoved_first_disk_time_column
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (γ:ℝ→M) (L W:(q:M)→TVec q)
    (E:Fin 2→ℝ→SpaceTimeModel) (b:ℝ×ℝ) (s:ℝ) (hs:H.originalMarkedOrbitDisk γ E b s∈(extChartAt STModel p).source) :
    let e:=extChartAt STModel p
    let F:=H.originalMarkedOrbitDisk γ E b
    let N:=H.originalMarkedOrbitTransverse γ L W E (b,s)
    let Ψ:=H.originalMarkedOrbitTube γ L W E
    let z:ℝ×((ℝ×ℝ)×ℝ):=(0,(b,s))
    DifferentiableAt ℝ (e ∘ Ψ) z →
      Ψ z=F s ∧ fderiv ℝ (e ∘ Ψ) z (1,(0,0))=chartForward p (F s) N ∧
      HasDerivAt (e ∘ F) (fderiv ℝ (e ∘ Ψ) z (0,(0,1))) s := by
  dsimp only
  intro hΨ
  let e:=extChartAt STModel p
  let F:=H.originalMarkedOrbitDisk γ E b
  let N:=H.originalMarkedOrbitTransverse γ L W E (b,s)
  let Ψ:=H.originalMarkedOrbitTube γ L W E
  let z:ℝ×((ℝ×ℝ)×ℝ):=(0,(b,s))
  let A:=fderiv ℝ (e ∘ Ψ) z
  have hOld (t:ℝ): Ψ (0,(b,t))=F t:=by
    change H.actualExpBase (F t,(0:ℝ) • H.originalMarkedOrbitTransverse γ L W E (b,t))=F t
    rw [zero_smul]
    have hz := congrArg (fun z:M×SpaceTimeModel => z.1) (H.actualExpPhase_zero_launch (F t))
    exact hz
  have hOne:HasFDerivAt (e ∘ Ψ) A z:=hΨ.hasFDerivAt
  have hHeight:HasDerivAt (fun t:ℝ => (t,(b,s))) (1,(0,0)) 0:=(hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (b,s))
  have hTime:HasDerivAt (fun t:ℝ => ((0:ℝ),(b,t))) (0,(0,1)) s:=(hasDerivAt_const s (0:ℝ)).prodMk ((hasDerivAt_const s b).prodMk (hasDerivAt_id' s))
  have h₁:=hOne.comp_hasDerivAt_of_eq 0 hHeight (show ((0:ℝ),(b,s))=z from rfl)
  have h₂:=hOne.comp_hasDerivAt_of_eq s hTime (show ((0:ℝ),(b,s))=z from rfl)
  let q:=F s
  let m:=chartForward p q
  let U:ℝ→L[ℝ]SpaceTimeModel:=(ContinuousLinearMap.id ℝ ℝ).smulRight (m N)
  have hU:HasFDerivAt (fun t:ℝ => m (t • N)) U 0:=by
    apply U.hasFDerivAt.congr_of_eventuallyEq
    exact Eventually.of_forall (fun t:ℝ => m.map_smul t N)
  have hQ:=H.other_end_actual_original_moving_zero_launch_differential_is_the_true_base_plus_direction
    (fun _:ℝ => q) (fun t:ℝ => t • N) 0 p hs continuousAt_const (zero_smul ℝ _) 0 U
    (hasFDerivAt_const (c:=e q) (x:=(0:ℝ))) hU
  rw [zero_add] at hQ
  have hV:U (1:ℝ)=m N:=one_smul ℝ _
  have hR:HasDerivAt (fun t:ℝ => e (Ψ (t,(b,s)))) (m N) 0:=hQ.hasDerivAt.congr_deriv hV
  refine ⟨hOld s,h₁.unique hR,?_⟩
  apply h₂.congr_of_eventuallyEq
  exact Eventually.of_forall (fun t:ℝ => congrArg e (hOld t).symm)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_second_exponential_at_each_zero_height_point_reads_its_native_transverse_and_the_unmoved_first_disk_time_column
