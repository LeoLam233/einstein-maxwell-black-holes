import TOD6_OTHER_END_ACTUAL_THE_TRUE_LONGITUDINAL_COLUMN_OF_THE_ORIGINAL_FIRST_SCREEN_DISK_IS_CONTINUOUS_OVER_ROUGH_INCOMING_LABELS_FROM_THEIR_REAL_TIME_JETS_ONLY_R4
import TOD6_OTHER_END_ACTUAL_THE_REAL_OBSERVER_NORMALIZED_SPACETIME_ORBIT_AND_TWO_ACTUAL_SCREEN_VECTORS_FOLLOW_ONE_SMOOTH_NATIVE_TANGENT_FRAME_EQUATION_READING_KAPPA_FROM_THE_SAME_PHYSICAL_DUAL
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_genuine_complete_marked_ode_pays_rough_clock_column_continuity
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P]
    (γ:P→ℝ→M) (L:(b:M)→TVec b) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (lam:(b:M)→TVec b→L[ℝ]ℝ) (x:P) (p:M)
    (hp:γ x 0∈(extChartAt STModel p).source) (hb:ContinuousAt (fun y:P => γ y 0) x)
    (hγ:∀ y:P,ContinuousAt (γ y) 0)
    (hState:ContinuousAt (fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) p 0) x)
    (hjet:∀ y:P,γ y 0∈(extChartAt STModel p).source →
      let Z:=writtenOriginalMarkedFrame (γ y) L (E y) p
      let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector lam p)
      HasDerivAt Z (G (Z 0)) 0 ∧ ContDiffAt ℝ ∞ G (Z 0)) :
    let F:=fun (a:ℝ×ℝ) (y:P) (s:ℝ) => H.actualExpBase (γ y s,a.1 • E y 0 s+a.2 • E y 1 s)
    ContinuousAt (fun q:(ℝ×ℝ)×P => chartForward p (F q.1 q.2 0) (mfderiv RModel STModel (F q.1 q.2) 0 (1:ℝ))) (0,x) := by
  let Z:=fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) p 0
  let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector lam p)
  have hG:ContinuousAt (fun y:P => G (Z y)) x := (hjet x hp).2.continuousAt.comp (f:=Z) hState
  apply H.other_end_actual_native_time_column_is_continuous_in_the_rough_incoming_frame_from_its_true_longitudinal_jets
    γ (fun y s => E y 0 s) (fun y s => E y 1 s) x p hp hb hState.snd.fst hState.snd.snd
    (fun y:P => (G (Z y)).1.1) (fun y:P => (G (Z y)).2.1) (fun y:P => (G (Z y)).2.2) hG.fst.fst hG.snd.fst hG.snd.snd
  intro y hy
  let Q:=writtenOriginalMarkedFrame (γ y) L (E y) p
  have hk:HasDerivAt Q (G (Z y)) 0 := (hjet y hy).1
  let f:=ContinuousLinearMap.fst ℝ GeodesicState (SpaceTimeModel×SpaceTimeModel)
  let g:=ContinuousLinearMap.snd ℝ GeodesicState (SpaceTimeModel×SpaceTimeModel)
  let u:=ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel
  let v:=ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel
  exact ⟨hγ y,(u.comp f).hasFDerivAt.comp_hasDerivAt 0 hk,
    (u.comp g).hasFDerivAt.comp_hasDerivAt 0 hk,(v.comp g).hasFDerivAt.comp_hasDerivAt 0 hk⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_genuine_complete_marked_ode_pays_rough_clock_column_continuity
