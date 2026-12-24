import TOD6_OTHER_END_ACTUAL_C30R_EACH_REGISTERED_ORIGINAL_CORNER_FOOT_CHART_OWNS_THE_NONZERO_ACTUAL_NULL_RAY_AND_VELOCITY_OF_ITS_OUTGOING_CLOCK_R2
import GEODESIC_ACTUAL_STATIONARY_ACCELERATION_R4
import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_PAST_CLOSED_HORIZON_AND_THE_REAL_CHRONOLOGICAL_FUTURE_OF_THE_SELECTED_SATURATED_END_ARE_PRESERVED_BY_EVERY_PHYSICAL_STATIONARY_TIME_WITHOUT_REVERSING_THE_AFFINE_READINGS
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

namespace ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
theorem a_genuine_stationary_translate_of_the_actual_positive_corner_axis_retains_the_original_receiving_foot_label_and_has_nonnegative_true_receiving_clock_on_an_entire_one_sided_interval
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}{p:M}
    {D:H.OriginalOneSideCornerJetBox p}{b:Bool}{U V:Set M}(A:D.ActualPhysicalFootChart b U)
    (s:ℝ){D':H.OriginalOneSideCornerJetBox (H.flow.eval s p)}(B:D'.ActualPhysicalFootChart b V)
    (selected:∀ᶠ t:ℝ in 𝓝 0,0<t→H.flow.eval s (A.trueOutgoingCornerRay t)∈closure V):
    let φ:=H.flow.eval s;let f:=φ∘A.trueOutgoingCornerRay;let h:=fun t:ℝ=>(B.read (f t)).2
    h 0=0 ∧ (∀ᶠ t:ℝ in 𝓝 0,ContDiffAt ℝ ∞ h t) ∧
      ∀ᶠ t:ℝ in 𝓝 0,0≤t→0≤h t ∧ f t=B.trueOutgoingCornerRay (h t):=by
  intro φ f h
  let q:=φ p;let face:=if b then H.HplusClosed else H.HminusClosed
  obtain ⟨ctr,_,_,_,src⟩:=A.its_outgoing_clock_column_is_the_nonzero_true_null_initial_velocity_and_its_short_positive_ray_lies_on_the_original_selected_closed_side
  have z:f 0=q:=congrArg φ ctr
  have read0:B.read (f 0)=0:=(congrArg B.read z).trans B.read_zero
  have h0:h 0=0:=congrArg Prod.snd read0
  let W:=OriginalCornerTransversePlane D.axis
  let inc:ℝ→L[ℝ](W×ℝ):=ContinuousLinearMap.inr ℝ W ℝ
  have it:Tendsto inc (𝓝 0) (𝓝 0):=(map_zero inc) ▸ inc.continuous.tendsto 0
  have fs:∀ᶠ t:ℝ in 𝓝 0,ContMDiffAt RModel STModel ∞ f t:=by
    filter_upwards [it.eventually A.flow_smooth] with t atA
    have ins:ContMDiffAt RModel 𝓘(ℝ,W×ℝ) ∞ inc t:=contMDiffAt_iff_contDiffAt.mpr inc.contDiff.contDiffAt
    exact (H.metric_stationary s).1.contMDiffAt.comp t (atA.comp t ins)
  have ft:Tendsto f (𝓝 0) (𝓝 q):=z ▸ fs.self_of_nhds.continuousAt.tendsto
  have hs:∀ᶠ t:ℝ in 𝓝 0,ContDiffAt ℝ ∞ h t:=by
    filter_upwards [fs,ft.eventually B.read_smooth] with t tS read
    have g:ContDiffAt ℝ ∞ (B.read∘f) t:=contMDiffAt_iff_contDiffAt.mp (read.comp t tS)
    exact g.snd
  obtain ⟨O,oo,oq,constant⟩:=B.any_original_physically_null_arc_inside_its_selected_closed_horizon_keeps_one_angular_label_in_its_true_reading_window_including_both_endpoints
  have keeps(z:M)(m:z∈face):φ z∈face:=by
    change z∈(if b then H.HplusClosed else H.HminusClosed) at m
    change φ z∈(if b then H.HplusClosed else H.HminusClosed)
    cases b with
    | false=>exact H.actual_Hminus_closed_stationary s m
    | true=>exact H.actual_Hplus_closed_stationary s m
  have data:∀ᶠ t:ℝ in 𝓝 0,ContinuousAt f t ∧ f t∈O ∧ (0<t→
      f t∈closure V∩face ∧ MDifferentiableAt RModel STModel f t ∧ H.g (f t) (velocity f t) (velocity f t)=0):=by
    filter_upwards [fs,ft.eventually (oo.mem_nhds oq),src,selected] with t sF inO re g
    refine ⟨sF.continuousAt,inO,fun pos=>⟨⟨g pos,keeps _ (re.2 pos).1.2⟩,sF.mdifferentiableAt (by simp),?_⟩⟩
    have df:MDifferentiableAt STModel STModel φ (A.trueOutgoingCornerRay t):=(H.metric_stationary s).1.contMDiffAt.mdifferentiableAt (by simp)
    have d:velocity f t=H.framePush s (A.trueOutgoingCornerRay t) (velocity A.trueOutgoingCornerRay t):=by
      unfold velocity;rw [mfderiv_comp t df re.1];rfl
    rw [d]
    exact (H.framePush_pair s _ _ _).trans (re.2 pos).2
  obtain ⟨r,rp,room⟩:=Metric.nhds_basis_ball.mem_iff.mp data
  refine ⟨h0,hs,?_⟩
  filter_upwards [Iio_mem_nhds rp,ft.eventually B.flow_read] with t tr rightInv
  intro tp
  rcases eq_or_lt_of_le tp with t0|tp'
  · subst t;rw [h0];exact ⟨le_rfl,z.trans B.flow_zero.symm⟩
  have rg(a:ℝ)(ha:a∈Icc 0 t):a∈ball 0 r:=by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ha.1];exact ha.2.trans_lt tr
  have cin:ContinuousOn f (Icc 0 t):=fun a ha=>(room (rg a ha)).1.continuousWithinAt
  have targets:MapsTo f (Icc 0 t) O:=fun a ha=>(room (rg a ha)).2.1
  have leftSide(a:ℝ)(ha:a∈Ioo 0 t):f a∈closure V∩face ∧ MDifferentiableAt RModel STModel f a ∧ H.g (f a) (velocity f a) (velocity f a)=0:=(room (rg a (Ioo_subset_Icc_self ha))).2.2 ha.1
  have eq: (B.read (f t)).1=(B.read (f 0)).1:=constant 0 t tp' f cin targets (fun a ha=>(leftSide a ha).1) (fun a ha=>(leftSide a ha).2) t ⟨tp,le_rfl⟩
  have mark:(B.read (f t)).1=0:=eq.trans (congrArg Prod.fst read0)
  have endM:=(room (rg t ⟨tp,le_rfl⟩)).2.2 tp'
  obtain ⟨inv,pos⟩:=rightInv endM.1.1 endM.1.2
  have coords:B.read (f t)=(0,h t):=Prod.ext mark rfl
  exact ⟨pos,inv.symm.trans (congrArg B.flow coords)⟩
end ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart.a_genuine_stationary_translate_of_the_actual_positive_corner_axis_retains_the_original_receiving_foot_label_and_has_nonnegative_true_receiving_clock_on_an_entire_one_sided_interval
