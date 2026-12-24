import TOD6_OTHER_END_ACTUAL_ONE_TRUE_SELECTED_CORNER_HORIZON_FOOT_CHART_WITH_ITS_OWN_LOCAL_READOUT_CLOSED_CLOCK_RADICAL_AND_POSITIVE_PHYSICAL_ANGULAR_METRIC_R2
import TOD6_OTHER_END_ACTUAL_TRUE_CLOCK_SHIFT_DROPS_OUT_OF_BOTH_REAL_SCREEN_METRIC_SLOTS_R3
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart.any_original_physically_null_arc_inside_its_selected_closed_horizon_keeps_one_angular_label_in_its_true_reading_window_including_both_endpoints
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} {D:H.OriginalOneSideCornerJetBox p} {up:Bool} {side:Set M}
    (B:D.ActualPhysicalFootChart up side):
    let face:=if up then H.HplusClosed else H.HminusClosed
    ∃O:Set M,IsOpen O ∧ p∈O ∧ ∀(a b:ℝ),a<b→∀γ:ℝ→M,ContinuousOn γ (Icc a b)→MapsTo γ (Icc a b) O→
      MapsTo γ (Ioo a b) (closure side∩face)→(∀t∈Ioo a b,MDifferentiableAt RModel STModel γ t ∧ H.g (γ t) (velocity γ t) (velocity γ t)=0)→
      ∀t∈Icc a b,(B.read (γ t)).1=(B.read (γ a)).1:=by
  intro face
  let V:=OriginalCornerTransversePlane D.axis
  let I:=𝓘(ℝ,V×ℝ)
  have bc:ContinuousAt B.read p:=B.read_smooth.self_of_nhds.continuousAt
  have bt:Tendsto B.read (𝓝 p) (𝓝 (0:V×ℝ)):=by simpa only [B.read_zero] using bc.tendsto
  have near:∀ᶠ q in 𝓝 p,ContMDiffAt STModel I ∞ B.read q ∧ ContMDiffAt I STModel ∞ B.flow (B.read q) ∧ B.read q∈ball (0:V×ℝ) B.width ∧
    (q∈closure side→q∈face→B.flow (B.read q)=q ∧ 0≤(B.read q).2):=by
    filter_upwards [B.read_smooth,bt.eventually B.flow_smooth,bt.eventually (isOpen_ball.mem_nhds (mem_ball_self B.positive_width)),B.flow_read] with q rc fc ball read
    exact ⟨rc,fc,ball,read⟩
  obtain ⟨O,good,oo,op⟩:=_root_.mem_nhds_iff.mp near
  refine ⟨O,oo,op,?_⟩
  intro a b ab γ c stay sheet vel
  let P:=fun t:ℝ=>(B.read (γ t)).1
  let s:=fun t:ℝ=>(B.read (γ t)).2
  have pc:ContinuousOn P (Icc a b):=fun t ht=>((good (stay ht)).1.continuousAt.comp_continuousWithinAt (c t ht)).fst
  have body(t:ℝ)(ht:t∈Ioo a b):DifferentiableAt ℝ P t ∧ deriv P t=0:=by
    have it:=Ioo_subset_Icc_self ht
    obtain ⟨rd,smooth,width,get⟩:=good (stay it)
    obtain ⟨dγ,null⟩:=vel t ht
    have real:DifferentiableAt ℝ (B.read ∘ γ) t:=mdifferentiableAt_iff_differentiableAt.mp ((rd.mdifferentiableAt (by simp)).comp t dγ)
    have dp:DifferentiableAt ℝ P t:=real.fst
    have ds:DifferentiableAt ℝ s t:=real.snd
    have ep:=get (sheet ht).1 (sheet ht).2
    have sm:max (dist (P t) 0) (dist (s t) 0)<B.width:=width
    obtain ⟨wx,wt⟩:=max_lt_iff.mp sm
    have ss:0≤s t:=ep.2
    have hi:s t≤B.width:=by simpa only [Real.dist_eq,sub_zero,abs_of_nonneg ss] using wt.le
    obtain ⟨rad,_,positive⟩:=B.true_metric (P t) wx (s t) ⟨ss,hi⟩
    have eq:γ=ᶠ[𝓝 t](fun x:ℝ=>B.flow (P x,s x)):=by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      have stat:=good (stay (Ioo_subset_Icc_self hx))
      exact (stat.2.2.2 (sheet hx).1 (sheet hx).2).1.symm
    have same:=H.two_genuine_sheet_parametrizations_that_match_after_an_actual_smooth_clock_shift_have_the_same_physical_screen_metric_under_their_angular_transition_without_differentiating_any_lipschitz_old_edge γ B.flow P s t dp ds (smooth.mdifferentiableAt (by simp)) eq rad 1 1
    have zero:fderiv ℝ P t 1=0:=by by_contra nz;exact (positive _ nz).ne' (same.symm.trans null)
    exact ⟨dp,dp.hasFDerivAt.hasDerivAt.deriv.trans zero⟩
  let c₀:=(a+b)/2
  have cp:c₀∈Ioo a b:=by change a<(a+b)/2 ∧ (a+b)/2<b;constructor <;> linarith
  have inner(t:ℝ)(ht:t∈Ioo a b):P t=P c₀:=isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (fun x hx=>(body x hx).1.differentiableWithinAt) (fun x hx=>(body x hx).2) ht cp
  have outer(t:ℝ)(ht:t∈Icc a b):P t=P c₀:=by
    have cl:t∈closure (Ioo a b):=by rwa [closure_Ioo ab.ne]
    have :NeBot (𝓝[Ioo a b] t):=mem_closure_iff_nhdsWithin_neBot.mp cl
    have hit:∀ᶠ x in 𝓝[Ioo a b] t,P x∈({P c₀}:Set V):=by
      have m:∀ᶠ x in 𝓝[Ioo a b] t,x∈Ioo a b:=self_mem_nhdsWithin
      exact m.mono (fun x hx=>inner x hx)
    exact isClosed_singleton.mem_of_tendsto ((pc t ht).mono Ioo_subset_Icc_self) hit
  exact fun t h=>(outer t h).trans (outer a ⟨le_rfl,ab.le⟩).symm
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart.any_original_physically_null_arc_inside_its_selected_closed_horizon_keeps_one_angular_label_in_its_true_reading_window_including_both_endpoints
