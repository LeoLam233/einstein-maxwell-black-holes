import C30RSeatEndsTheMetricJetOfTheActualNonlinearInnerSwitchFeedsBothLogPowerBarriersWithTheirTruePressureAndTrueMeanCurvatureOnEverySufficientlyLateRatioBandR4
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Tod4
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ

/-- The divergence is a pointwise property of the first jet, not of a
choice of one common open chart for all the different signed doubles. -/
theorem the_true_physical_graph_divergence_at_one_event_is_its_native_first_jet_scalar_as_soon_as_its_own_first_derivatives_and_pressure_exist
    (G:Cov2)(q:GraphSlopeField)(x:E)(fg:DifferentiableAt ℝ G x)(fp:DifferentiableAt ℝ q x)
    (S:(G x).transpose=G x)(XN:(G x).det<0)(P:0<stationaryGraphPressure G q x):
    c30rTod5NativeBarrierMeanFromFirstJet (c30rTod5NativeBarrierFirstJetOf G q x)=
      chartVectorDivergence G (stationaryGraphNormalCoord G q) x:=by
  let f:E→C30RTod5BarrierSlot:=fun y=>(G y,q y)
  have dG (i j:Ix4):DifferentiableAt ℝ (fun y=>G y i j) x:=differentiableAt_pi.mp (differentiableAt_pi.mp fg i) j
  have dq (j:Ix3):DifferentiableAt ℝ (fun y=>q y j) x:=differentiableAt_pi.mp fp j
  have df:DifferentiableAt ℝ f x:=fg.prodMk fp
  let V:Set Mat:={m|m.det<0}
  have ds:ContDiff ℝ ∞ (fun m:Mat=>m.det):=contDiffOn_univ.mp
    (actualMatrix_det_contDiffOn (univ:Set Mat) id (fun i j=>by fun_prop))
  have vo':IsOpen V:=isOpen_lt ds.continuous continuous_const
  have neigh:∀ᶠ y in 𝓝 x,(G y).det<0:=fg.continuousAt.preimage_mem_nhds (vo'.mem_nhds XN)
  have inv (i j:Ix4):DifferentiableAt ℝ (fun y=>(G y)⁻¹ i j) x:=by
    have h:=actualMatrix_inverse_coefficient_contDiffOn V id (fun i j=>by fun_prop) (fun y Y=>(show y.det<0 from Y).ne) i j
    exact ((h.contDiffAt (vo'.mem_nhds XN)).differentiableAt (by simp)).comp x fg
  have fn (i : Ix4) := stationaryGraphNormalCoord_differentiable G q x inv dq P i
  have w := chartVolume_weighted_actual G (stationaryGraphNormalCoord G q) x dG S XN fn
  have vo : chartVolumeDensity G x=Real.sqrt (-(G x).det) := by
    unfold chartVolumeDensity
    rw [abs_of_neg XN]
  have v₀ : 0<Real.sqrt (-(G x).det) := Real.sqrt_pos.2 (neg_pos.mpr XN)
  obtain ⟨OO,_,FF,_⟩ := c30rTod5_the_native_barrier_mean_is_smooth_on_its_own_pressure_admissible_first_jet_domain
  have A : f x∈c30rTod5BarrierSlotDomain := ⟨XN,P⟩
  change _/Real.sqrt (-(G x).det)=_
  apply (div_eq_iff v₀.ne').2
  rw [←vo,mul_comm,←w]
  apply Finset.sum_congr rfl
  intro i _
  have fc := ((FF i).contDiffAt (OO.mem_nhds A)).differentiableAt (by simp)
  have win : (c30rTod5NativeWeightedBarrierSlot i∘f)=ᶠ[𝓝 x]
      (fun y=>chartVolumeDensity G y*stationaryGraphNormalCoord G q y i) := by
    filter_upwards [neigh] with y Y
    unfold c30rTod5NativeWeightedBarrierSlot chartVolumeDensity stationaryGraphNormalCoord
    change Real.sqrt (-(G y).det)*(_-_)/_ = Real.sqrt |(G y).det| * (_/_)
    rw [abs_of_neg Y,mul_div_assoc]
    rfl
  change (fderiv ℝ (c30rTod5NativeWeightedBarrierSlot i) (f x)) (fderiv ℝ f x (eAxis i)) =
    fderiv ℝ (fun y=>chartVolumeDensity G y*stationaryGraphNormalCoord G q y i) x (eAxis i)
  rw [←win.fderiv_eq,fderiv_comp x fc df,ContinuousLinearMap.comp_apply] <;> rfl

/-- Uniformity here precedes the arbitrary selection of the physical
signed double, its event, and its chart.  The graph can therefore be
tested at every sufficiently late cut even when their carriers differ. -/
theorem the_actual_signed_inner_comparison_barriers_keep_their_true_pressure_and_mean_curvature_under_the_same_uniform_metric_jet_error_at_arbitrary_events_of_different_installed_late_cuts
    (K:Set C30RTod5BarrierFirstJet)(kc:IsCompact K)(ko:K⊆c30rTod5BarrierFirstJetDomain)
    (α c D:ℝ)(αp:0<α)(αl:α<1)(cp:0<c)(dp:0≤D):
    ∃η>0,∀e∈Ioo (0:ℝ) η,∀(G M:Cov2)(q:GraphSlopeField)(x:E),
    DifferentiableAt ℝ G x→DifferentiableAt ℝ M x→DifferentiableAt ℝ q x→
    (G x).transpose=G x→(M x).transpose=M x→
    c30rTod5NativeBarrierFirstJetOf M q x∈K→
    ‖actualPhysicalFullMetricJet G x-actualPhysicalFullMetricJet M x‖≤D*e→
    (G x).det<0 ∧ 0<stationaryGraphPressure G q x ∧
    (chartVectorDivergence M (stationaryGraphNormalCoord M q) x≤ -c*e^α →
      chartVectorDivergence G (stationaryGraphNormalCoord G q) x≤ -(c/2)*e^α) ∧
    (c*e^α≤chartVectorDivergence M (stationaryGraphNormalCoord M q) x →
      (c/2)*e^α≤chartVectorDivergence G (stationaryGraphNormalCoord G q) x):=by
  let _ : FiniteDimensional ℝ C30RTod5BarrierFirstJet := by
    change FiniteDimensional ℝ (C30RTod5BarrierSlot×(Ix4→C30RTod5BarrierSlot))
    infer_instance
  let _ : ProperSpace C30RTod5BarrierFirstJet := FiniteDimensional.proper ℝ _
  let F:=c30rTod5NativeBarrierMeanFromFirstJet
  obtain ⟨_,OO,_,fD⟩:=c30rTod5_the_native_barrier_mean_is_smooth_on_its_own_pressure_admissible_first_jet_domain
  obtain ⟨d,d₀,B,B₀,comp⟩:=c30rTod5_one_true_compact_model_jet_set_pays_its_uniform_nearby_scalar_error_by_the_same_derivative
    c30rTod5BarrierFirstJetDomain K OO kc ko F (fD.of_le (by simp))
  let θ:=c/(2*(B*D+1))
  have θ₀:0<θ:=div_pos cp (by positivity)
  have p₀:0<1-α:=sub_pos.mpr αl
  have lim:ContinuousAt (fun e:ℝ=>e^(1-α)) 0:=Real.continuousAt_rpow_const _ _ (Or.inr p₀.le)
  have zero:(0:ℝ)^(1-α)<θ:=by rwa [Real.zero_rpow p₀.ne']
  obtain ⟨r,r₀,bound⟩:=Metric.eventually_nhds_iff.mp (lim.eventually (gt_mem_nhds zero))
  refine ⟨min r (d/(D+1)),lt_min r₀ (div_pos d₀ (by positivity)),?_⟩
  intro e ee G M q x gd md qd gS mS old price
  have er:dist e 0<r:=by simpa only [Real.dist_eq,sub_zero,abs_of_pos ee.1] using (lt_min_iff.mp ee.2).1
  have ed:D*e≤d:=by
    have eb: e≤d/(D+1):=(lt_min_iff.mp ee.2).2.le
    have eb':= (le_div_iff₀ (by positivity : 0<D+1)).mp eb
    nlinarith only [eb',ee.1]
  have jet:=the_same_real_comparison_graph_retains_the_entire_first_jet_price_of_its_actual_nonlinear_end_switch_with_constant_one G M q x (D*e) gd md qd price
  let o:=c30rTod5NativeBarrierFirstJetOf M q x
  let n:=c30rTod5NativeBarrierFirstJetOf G q x
  have jdist:dist n o≤D*e:=by rw [dist_eq_norm];exact jet
  obtain ⟨hN,hΔ⟩:=comp o old n (jdist.trans ed)
  have hO:=ko old
  have RO:=the_true_physical_graph_divergence_at_one_event_is_its_native_first_jet_scalar_as_soon_as_its_own_first_derivatives_and_pressure_exist M q x md qd mS hO.1.1 hO.1.2
  have RN:=the_true_physical_graph_divergence_at_one_event_is_its_native_first_jet_scalar_as_soon_as_its_own_first_derivatives_and_pressure_exist G q x gd qd gS hN.1.1 hN.1.2
  have pow:0<e^α:=Real.rpow_pos_of_pos ee.1 _
  have mul:e^α*e^(1-α)=e:=by rw [←Real.rpow_add ee.1,show α+(1-α)=1 by ring,Real.rpow_one]
  have k:=(lt_div_iff₀ (by positivity : 0<2*(B*D+1))).mp (bound er)
  have k':=mul_lt_mul_of_pos_left k pow
  rw [←mul_assoc,mul] at k'
  have EC:B*(D*e)≤c/2*e^α:=by nlinarith only [k',ee.1]
  have Δ:= hΔ.trans (mul_le_mul_of_nonneg_left jdist B₀)
  change |c30rTod5NativeBarrierMeanFromFirstJet (c30rTod5NativeBarrierFirstJetOf G q x)-
    c30rTod5NativeBarrierMeanFromFirstJet (c30rTod5NativeBarrierFirstJetOf M q x)|≤_ at Δ
  rw [RN,RO] at Δ
  exact ⟨hN.1.1,hN.1.2,(fun h=>by linarith only [(abs_le.mp Δ).2,EC,h]),
    fun h=>by linarith only [(abs_le.mp Δ).1,EC,h]⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_physical_graph_divergence_at_one_event_is_its_native_first_jet_scalar_as_soon_as_its_own_first_derivatives_and_pressure_exist
#print axioms EMClassification.C30RSeatEnds.the_actual_signed_inner_comparison_barriers_keep_their_true_pressure_and_mean_curvature_under_the_same_uniform_metric_jet_error_at_arbitrary_events_of_different_installed_late_cuts
