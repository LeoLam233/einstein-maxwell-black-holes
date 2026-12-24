import TOD6_OTHER_END_ACTUAL_EVERY_TRUE_INCOMING_ORTHONORMAL_MARKED_STATE_HAS_A_SMOOTH_NATIVE_DOUBLE_EXPONENTIAL_IN_AN_OPEN_AMBIENT_PHASE_CHART_WITH_THE_ORIGINAL_METRIC_AND_AUXILIARY_OBSERVER_R5
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_TWO_STAGE_EXPONENTIAL_TUBE_IS_SMOOTH_IN_THE_TRUE_ORIGINAL_GENERATOR_TIME_BOTH_SCREEN_COORDINATES_AND_TRANSVERSE_HEIGHT_ON_EACH_PHYSICAL_FRAME_ORBIT_R4
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def ClassificationInput.originalChartDoubleExponentialFromMarkedState (H:ClassificationInput (M:=M) (S:=S))
    (j:M) (W:(a:M)→TVec a) (v:ℝ×((ℝ×ℝ)×OriginalMarkedFrameState)) : M :=
  let e:=extChartAt STModel j
  let q:=v.2.2
  let a:=e.symm q.1.1
  let D:=originalMarkedScreenWrite j q
  let K:=(H.generatorActualTransportEnd ((a,D v.2.1),chartBackward j a q.1.2)).2
  let F:=fun w:ℝ×ℝ => H.actualExpBase (a,D w)
  let X:=mfderiv 𝓘(ℝ,ℝ×ℝ) STModel F v.2.1
  let N:=H.originalHorizonPhysicalTransverse (F v.2.1) K (X (1,0)) (X (0,1)) (W (F v.2.1))
  H.actualExpBase (F v.2.1,v.1 • N)

/-- Reconstruction is exact, including the derivatives in the two true disk
slots defining N: both disk maps are equal on their entire parameter space.
No differentiability of an incoming label or off-sheet extension of L. -/
theorem ClassificationInput.other_end_original_written_and_physical_marked_tubes_agree_on_every_chart_of_the_real_frame
    (H:ClassificationInput (M:=M) (S:=S)) (j:M) (γ:ℝ→M) (L W:(a:M)→TVec a)
    (E:Fin 2→ℝ→SpaceTimeModel) (t:ℝ) (hs:γ t∈(extChartAt STModel j).source) (w:ℝ×ℝ) (h:ℝ) :
    H.originalChartDoubleExponentialFromMarkedState j W (h,(w,writtenOriginalMarkedFrame γ L E j t))=
      H.originalMarkedOrbitTube γ L W E (h,(w,t)) := by
  let q:=writtenOriginalMarkedFrame γ L E j t
  let e:=extChartAt STModel j
  have hb:e.symm q.1.1=γ t:=e.left_inv hs
  have hK:chartBackward j (e.symm q.1.1) q.1.2=L (γ t):=by
    rw [hb]
    exact chartBackward_forward j (γ t) hs _
  have hD:originalMarkedScreenWrite j q=genuineScreenDiskLaunch (E 0 t) (E 1 t):=by
    apply ContinuousLinearMap.ext
    intro b
    change chartBackward j (e.symm q.1.1) (b.1 • chartForward j (γ t) (E 0 t)+b.2 • chartForward j (γ t) (E 1 t))=b.1 • E 0 t+b.2 • E 1 t
    rw [hb,(chartBackward j (γ t)).map_add,(chartBackward j (γ t)).map_smul,(chartBackward j (γ t)).map_smul]
    exact congrArg₂ (·+·) (congrArg (fun v:SpaceTimeModel => b.1 • v) (chartBackward_forward j (γ t) hs (E 0 t))) (congrArg (fun v:SpaceTimeModel => b.2 • v) (chartBackward_forward j (γ t) hs (E 1 t)))
  let Build:=fun (a:M) (D:(ℝ×ℝ)→L[ℝ]SpaceTimeModel) (l:SpaceTimeModel) =>
    let F:=fun v:ℝ×ℝ => H.actualExpBase (a,D v)
    let K:=(H.generatorActualTransportEnd ((a,D w),l)).2
    let X:=mfderiv 𝓘(ℝ,ℝ×ℝ) STModel F w
    let N:=H.originalHorizonPhysicalTransverse (F w) K (X (1,0)) (X (0,1)) (W (F w))
    H.actualExpBase (F w,h • N)
  exact (congrArg (fun a:M => Build a (originalMarkedScreenWrite j q) (chartBackward j (e.symm q.1.1) q.1.2)) hb).trans
    (congrArg₂ (Build (γ t)) hD hK)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_original_written_and_physical_marked_tubes_agree_on_every_chart_of_the_real_frame
