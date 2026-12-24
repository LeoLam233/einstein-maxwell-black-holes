import TOD6_OTHER_END_ACTUAL_THE_TRUE_SPATIAL_DIFFERENTIAL_OF_EVERY_ADMITTED_ORIGINAL_LINEAR_SCREEN_DISK_IS_THE_NATIVE_JACOBIAN_OF_THE_ACTUAL_GEODESIC_FLOW_R2
import TOD6_OTHER_END_ACTUAL_ACTUAL_PHYSICAL_EXPONENTIAL_WITH_MOVING_BASE_AND_DIRECTION_IS_CONTINUOUS_AT_EVERY_ADMITTED_INITIAL_PHASE
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- In particular the compact orbit closure may have no smooth
structure. The phase Jacobian differentiates only β and varies
continuously in the topological frame parameter. -/
theorem ClassificationInput.other_end_actual_screen_spatial_mfderivatives_are_continuous_over_an_arbitrary_native_topological_frame_family
    (H:ClassificationInput (M:=M) (S:=S)) {P Q:Type*} [TopologicalSpace P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (b:P→M) (D:P→Q→L[ℝ]SpaceTimeModel) (x:P) (β:Q) (p:M) (hp:b x∈(extChartAt STModel p).source)
    (hb:ContinuousAt b x) (hD:ContinuousAt (fun y:P => (chartForward p (b y)).comp (D y)) x)
    {o:SpaceTimeModel} (A:ActualChartIVP (coordTensor H.g p) (extChartAt STModel p).target o)
    (hA:phaseIn p (b x,D x β)∈A.domain) :
    let F:=fun (w:Q) (y:P) => H.actualExpBase (b y,D y w)
    ContinuousAt (fun q:Q×P => F q.1 q.2) (β,x) ∧ ∀ d:Q,
      ContinuousAt (fun q:Q×P => chartForward p (F q.1 q.2)
        (mfderiv 𝓘(ℝ,Q) STModel (fun w => F w q.2) q.1 d)) (β,x) := by
  dsimp only
  let e:=extChartAt STModel p
  let z:Q×P:=(β,x)
  let B:=fun y:P => (chartForward p (b y)).comp (D y)
  let π:Q×P→P:=Prod.snd
  let v:=fun q:Q×P => B q.2 q.1
  let χ:=fun q:Q×P => (e (b q.2),v q)
  let F:=fun (w:Q) (y:P) => H.actualExpBase (b y,D y w)
  have hB : ContinuousAt (B ∘ π) z := hD.comp (f:=π) continuous_snd.continuousAt
  have hv : ContinuousAt v z := hB.clm_apply continuous_fst.continuousAt
  have hb' : ContinuousAt (b ∘ π) z := hb.comp (f:=π) continuous_snd.continuousAt
  have hE : ContinuousAt e (b x) := (continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hp)
  have heB : ContinuousAt (fun q:Q×P => e (b q.2)) z := hE.comp (f:=fun q:Q×P => b q.2) hb'
  have hχ : ContinuousAt χ z := heB.prodMk hv
  have hζ : χ z∈A.domain := hA
  have hF : ContinuousAt (fun q:Q×P => F q.1 q.2) z := by
    have hExact := H.other_end_actual_native_exp_has_one_exact_written_germ_over_any_moving_admitted_physical_phase
      (fun q:Q×P => b q.2) (fun q:Q×P => D q.2 q.1) z p hp hb' hv A hA
    have hPos : ContinuousAt (fun q:Q×P => A.exp (χ q)) z :=
      (A.joint_regular hζ).snd.continuousAt.comp (f:=χ) hχ
    have ht : A.exp (χ z)∈e.target := by
      rw [←A.unitArc_one hζ]
      exact (A.unitArc_true hζ 1 ⟨by norm_num,le_rfl⟩).1
    have hInv := (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds ht)
    apply (hInv.comp (f:=fun q:Q×P => A.exp (χ q)) hPos).congr_of_eventuallyEq
    filter_upwards [hExact] with q hq
    exact (e.left_inv hq.1).symm.trans (congrArg e.symm hq.2)
  refine ⟨hF,?_⟩
  intro d
  have hJ : ContDiffAt ℝ (1+1) A.exp (χ z) := (A.joint_regular hζ).snd
  have hMap : ContinuousAt (fun q:Q×P => fderiv ℝ A.exp (χ q)) z :=
    hJ.fderiv_right_succ.continuousAt.comp hχ
  have hV : ContinuousAt (fun q:Q×P => ((0:SpaceTimeModel),B q.2 d)) z :=
    continuousAt_const.prodMk (hB.clm_apply continuousAt_const)
  apply (hMap.clm_apply hV).congr_of_eventuallyEq
  filter_upwards [hχ.preimage_mem_nhds (A.domain_open.mem_nhds hζ),
    hb'.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hp)] with q hq hq'
  exact (H.other_end_actual_every_admitted_native_linear_screen_has_its_true_spatial_derivative_in_the_geodesic_flow
    (b q.2) p (D q.2) q.1 hq' A hq).2 d

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_screen_spatial_mfderivatives_are_continuous_over_an_arbitrary_native_topological_frame_family
