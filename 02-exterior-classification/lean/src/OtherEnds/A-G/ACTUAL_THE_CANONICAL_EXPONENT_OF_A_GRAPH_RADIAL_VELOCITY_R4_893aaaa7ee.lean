import TOD6_OTHER_END_ACTUAL_THE_SAME_CHART_GEODESIC_EXPONENT_HAS_A_CONTINUOUS_RADIAL_JET_FOR_EVERY_NEARBY_MOVING_EDGE_PHASE_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_OUTSIDE_DEFINING_AFFINE_GERM_R6
import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_LAMBDA_LABEL_PROJECTS_TO_THE_TRUE_OLD_CUT_CLOSURE_AND_THE_REAL_DOC_FRONTIER_R2
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- Genuine written positions and radial velocities for the *canonical*
physical exponential in one actual ordinary-sheet graph. No independent
radial-jet witness or smooth structure on the parameter space is assumed. -/
theorem ClassificationInput.other_end_actual_same_moving_ordinary_horizon_phases_have_a_genuine_affine_exponential_jet
    (H : ClassificationInput (M:=M) (S:=S)) {P : Type*} [TopologicalSpace P]
    (b : P→M) (N : (x:P)→TVec (b x)) (x:P) (hb : ContinuousAt b x)
    (hN : ContinuousAt (fun y => chartForward (b x) (b y) (N y)) x)
    {V : Set M} (D : H.ActualHorizonGraphBox (b x) V) :
    let e := extChartAt STModel (b x)
    let o := e (b x)
    ∃ Y W : ℝ×P→SpaceTimeModel, ContinuousAt Y (0,x) ∧ Y (0,x)=0 ∧
      ContinuousAt W (0,x) ∧ W (0,x)=D.L.symm (chartForward (b x) (b x) (N x)) ∧
      (∀ᶠ q in 𝓝 ((0:ℝ),x), H.actualExpBase (b q.2,q.1 • N q.2)=e.symm (o+D.L (Y q))) ∧
      (∀ᶠ q in 𝓝 ((0:ℝ),x), HasDerivAt (fun s => Y (s,q.2)) (W q) q.1) ∧
      ∀ᶠ y in 𝓝 x, Y (0,y)=D.L.symm (e (b y)-o) := by
  let p := b x
  let e := extChartAt STModel p
  let a := fun y => e (b y)
  let v := fun y => chartForward p (b y) (N y)
  let o := a x
  have hp : p∈e.source := mem_extChartAt_source p
  have hSrc : ∀ᶠ y in 𝓝 x, b y∈e.source := hb.tendsto.eventually ((isOpen_extChartAt_source p).mem_nhds hp)
  have ha : ContinuousAt a x :=
    ((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hp)).comp hb
  obtain ⟨A⟩ := actualChartIVP_exists H.g H.g_smooth H.lorentz p e.target
    (isOpen_extChartAt_target p) (Subset.refl _) o (e.map_source hp)
  let hG := actualWritten_regularSpray H.g H.g_smooth H.lorentz p (Subset.refl e.target)
  let m : ℝ×P→GeodesicState := fun q => (a q.2,q.1 • v q.2)
  let Z := fun q => A.exp (m q)
  let U := fun q => (fderiv ℝ A.exp (m q)) (0,v q.2)
  obtain ⟨hZ,hU,hU0,hZ0,hJ⟩ :=
    other_end_actual_moving_geodesic_chart_phases_have_the_true_continuous_radial_jet a v x A hG ha hN
  change ContinuousAt Z (0,x) at hZ
  change ContinuousAt U (0,x) at hU
  change U (0,x)=v x at hU0
  change ∀ᶠ y in 𝓝 x, Z (0,y)=a y at hZ0
  change ∀ᶠ q in 𝓝 ((0:ℝ),x), m q∈A.domain ∧ HasDerivAt (fun s => Z (s,q.2)) (U q) q.1 at hJ
  let Y := fun q => D.L.symm (Z q-o)
  let W := fun q => D.L.symm (U q)
  refine ⟨Y,W,D.L.symm.continuous.continuousAt.comp (hZ.sub continuousAt_const),?_,
    D.L.symm.continuous.continuousAt.comp hU,?_,?_,?_,?_⟩
  · change D.L.symm (Z (0,x)-a x)=0
    rw [hZ0.self_of_nhds,sub_self,map_zero]
  · exact congrArg D.L.symm hU0
  · have ht : Tendsto (Prod.snd : ℝ×P→P) (𝓝 ((0:ℝ),x)) (𝓝 x) := continuous_snd.continuousAt.tendsto
    have hs : ∀ᶠ q in 𝓝 ((0:ℝ),x), b q.2∈e.source := ht.eventually hSrc
    filter_upwards [hJ,hs] with q hj hq
    have heq : phaseOut p (m q)=(b q.2,q.1 • N q.2) := by
      apply Prod.ext (e.left_inv hq)
      change mfderiv STModel STModel e.symm (a q.2) (q.1 • v q.2)=q.1 • N q.2
      have hv : mfderiv STModel STModel e.symm (a q.2) (q.1 • v q.2) = q.1 • mfderiv STModel STModel e.symm (a q.2) (v q.2) :=
        (mfderiv STModel STModel e.symm (a q.2)).map_smul q.1 (v q.2)
      exact hv.trans (congrArg (fun w : SpaceTimeModel => q.1 • w) (chartBackward_forward p (b q.2) hq (N q.2)))
    have hpEq : H.actualExpBase (b q.2,q.1 • N q.2)=e.symm (Z q) :=
      (congrArg H.actualExpBase heq).symm.trans (H.actualExpBase_eq_written_launch p A (Subset.refl _) hj.1)
    refine hpEq.trans (congrArg e.symm ?_)
    change Z q=o+D.L (D.L.symm (Z q-o))
    rw [D.L.apply_symm_apply]
    abel
  · filter_upwards [hJ] with q hj
    exact D.L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt q.1 (hj.2.sub_const o)
  · filter_upwards [hZ0] with y hy
    exact congrArg (fun w => D.L.symm (w-o)) hy

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_same_moving_ordinary_horizon_phases_have_a_genuine_affine_exponential_jet
