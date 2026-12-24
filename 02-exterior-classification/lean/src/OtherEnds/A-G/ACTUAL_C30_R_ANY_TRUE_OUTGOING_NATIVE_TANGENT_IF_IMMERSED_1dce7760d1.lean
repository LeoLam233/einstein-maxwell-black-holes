import TOD6_OTHER_END_ACTUAL_C30R_TRUE_CURVES_AGREEING_ONLY_ON_THE_CLOSED_OUTGOING_HALF_AXIS_ALREADY_HAVE_IDENTICAL_ORIGINAL_ENDPOINT_VELOCITIES_R5
import TOD6_OTHER_END_ACTUAL_C30R_EACH_REGISTERED_ORIGINAL_CORNER_FOOT_CHART_OWNS_THE_NONZERO_ACTUAL_NULL_RAY_AND_VELOCITY_OF_ITS_OUTGOING_CLOCK_R2
import GEODESIC_ACTUAL_STATIONARY_ACCELERATION_R4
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
theorem any_smooth_immersed_outgoing_null_arc_in_the_selected_closed_horizon_has_the_actual_angular_origin_and_is_a_positive_multiple_of_the_registered_native_clock_at_the_lip
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}{q:M}
    {D:H.OriginalOneSideCornerJetBox q}{b:Bool}{V:Set M}(B:D.ActualPhysicalFootChart b V)
    (f:ℝ→M)(z:f 0=q)(fs:∀ᶠ t:ℝ in 𝓝 0,ContMDiffAt RModel STModel ∞ f t)
    (non:velocity f 0≠0)
    (src:∀ᶠ t:ℝ in 𝓝 0,0<t→f t∈closure V∩(if b then H.HplusClosed else H.HminusClosed) ∧ H.g (f t) (velocity f t) (velocity f t)=0):
    let h:=fun t:ℝ=>(B.read (f t)).2
    h 0=0 ∧ (∀ᶠ t:ℝ in 𝓝 0,0≤t→0≤h t ∧ f t=B.trueOutgoingCornerRay (h t)) ∧
      0<deriv h 0 ∧ velocity f 0=deriv h 0 • B.trueOutgoingClockColumn:=by
  intro h
  let face:=if b then H.HplusClosed else H.HminusClosed
  have read0:B.read (f 0)=0:=(congrArg B.read z).trans B.read_zero
  have h0:h 0=0:=congrArg Prod.snd read0
  have ft:Tendsto f (𝓝 0) (𝓝 q):=z ▸ fs.self_of_nhds.continuousAt.tendsto
  have hs:∀ᶠ t:ℝ in 𝓝 0,ContDiffAt ℝ ∞ h t:=by
    filter_upwards [fs,ft.eventually B.read_smooth] with t tS read
    have g:ContDiffAt ℝ ∞ (B.read∘f) t:=contMDiffAt_iff_contDiffAt.mp (read.comp t tS)
    exact g.snd
  obtain ⟨O,oo,oq,constant⟩:=B.any_original_physically_null_arc_inside_its_selected_closed_horizon_keeps_one_angular_label_in_its_true_reading_window_including_both_endpoints
  have data:∀ᶠ t:ℝ in 𝓝 0,ContinuousAt f t ∧ f t∈O ∧ (0<t→
      f t∈closure V∩face ∧ MDifferentiableAt RModel STModel f t ∧ H.g (f t) (velocity f t) (velocity f t)=0):=by
    filter_upwards [fs,ft.eventually (oo.mem_nhds oq),src] with t rf ir pay
    exact ⟨rf.continuousAt,ir,fun pos=>⟨(pay pos).1,rf.mdifferentiableAt (by simp),(pay pos).2⟩⟩
  obtain ⟨r,rp,room⟩:=Metric.nhds_basis_ball.mem_iff.mp data
  have reach:∀ᶠ t:ℝ in 𝓝 0,0≤t→0≤h t ∧ f t=B.trueOutgoingCornerRay (h t):=by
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
  let β:=B.trueOutgoingCornerRay
  let u:=deriv h 0
  obtain ⟨_,bv,_,_,bS⟩:=B.its_outgoing_clock_column_is_the_nonzero_true_null_initial_velocity_and_its_short_positive_ray_lies_on_the_original_selected_closed_side
  have bd:MDifferentiableAt RModel STModel β (h 0):=h0.symm ▸ bS.self_of_nhds.1
  have d:HasDerivAt h u 0:=hs.self_of_nhds.differentiableAt (by simp) |>.hasDerivAt
  have kh:MDifferentiableAt RModel RModel h 0:=mdifferentiableAt_iff_differentiableAt.mpr d.differentiableAt
  have pos:0≤u:=a_differentiable_real_clock_starting_at_zero_and_nonnegative_on_its_original_outgoing_half_interval_has_nonnegative_speed h u d h0 (reach.mono fun _ ht r=>(ht r).1)
  have right:velocity (β∘h) 0=u • B.trueOutgoingClockColumn:=by
    change mfderiv RModel STModel (β∘h) 0 (1:ℝ)=_
    rw [mfderiv_comp 0 bd kh,mfderiv_eq_fderiv]
    change mfderiv RModel STModel β (h 0) u=_
    let L:ℝ→L[ℝ]SpaceTimeModel:=mfderiv RModel STModel β 0
    have hz:h 0=0:=h0
    let family:ℝ→(ℝ→L[ℝ]SpaceTimeModel):=fun t=>mfderiv RModel STModel β t
    have hm:family (h 0)=family 0:=congrArg family hz
    have lv:L (1:ℝ)=B.trueOutgoingClockColumn:=bv
    have mu:u=u • (1:ℝ):=by simp
    exact (congrArg (fun g:ℝ→L[ℝ]SpaceTimeModel=>g u) hm).trans
      ((congrArg L mu).trans ((L.map_smul u (1:ℝ)).trans
        (congrArg (fun w:SpaceTimeModel=>u • w) lv)))
  have matched:∀ᶠ t:ℝ in 𝓝 0,0≤t→f t=(β∘h) t:=reach.mono (fun _ hh ht=>(hh ht).2)
  have actual:velocity f 0=u • B.trueOutgoingClockColumn:=(two_differentiable_spacetime_curves_agreeing_on_the_closed_positive_parameter_germ_have_the_same_actual_velocity_at_the_endpoint f (β∘h) (fs.self_of_nhds.mdifferentiableAt (by simp)) (bd.comp 0 kh) matched).trans right
  refine ⟨h0,reach,lt_of_le_of_ne pos (fun zero=>?_ ),actual⟩
  have uz:u=0:=zero.symm
  have killed:u • B.trueOutgoingClockColumn=(0:SpaceTimeModel):=by rw [uz,zero_smul]
  exact non (actual.trans killed)
end ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart.any_smooth_immersed_outgoing_null_arc_in_the_selected_closed_horizon_has_the_actual_angular_origin_and_is_a_positive_multiple_of_the_registered_native_clock_at_the_lip
