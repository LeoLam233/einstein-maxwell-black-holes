import TOD2_FORWARD_KN_ACTUAL_THE_SYMMETRIZED_TRUE_COVARIANT_SHIFT_JET_IS_ITS_TWO_MIXED_VELOCITIES_MINUS_THE_MEASURED_CONTRACTION_OF_THE_SPATIAL_KOSZUL_JET_M41
import TOD2_FORWARD_KN_ACTUAL_THE_TIME_ROW_OF_THE_ORIGINAL_INVERSE_ADM_METRIC_IS_DETERMINED_BY_THE_MEASURED_PHYSICAL_SHIFT_WITHOUT_AN_INVERSE_LAPSE_REGISTER_M43
import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_SECOND_FUNDAMENTAL_FORM_OF_THE_NATIVE_SECTION_IS_ITS_MEASURED_LAPSE_TIMES_THE_TIME_CHRISTOFFEL_ROW_WITH_ITS_ORIGINAL_UNIT_NORMAL_M42

/-! Twice the physical time Christoffel equals g^{00} times the
symmetrized intrinsic shift derivative minus the time derivative of h.
On a stationary section its actual second form therefore directly
forces the exact Killing jet used by the rotating Cartan theorem. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7100000
local notation "E" => SpaceTimeModel

theorem kn_actual_twice_the_true_time_Christoffel_is_the_original_inverse_time_metric_times_the_native_symmetric_shift_jet_minus_the_native_time_derivative
    (G:Cov2) (t:ℝ) (x:SpaceModel) (i j:Ix3):
    let σ:=restTimeWrittenSlice t
    let y:=σ x
    let h:=fun z=>restMassPhysicalSpatialBlock G (σ z)
    let ξ:=fun (z:SpaceModel) (k:Ix3)=>G (σ z) 0 k.succ
    let J:=actualRecoveryCovectorJet h ξ x
    MetricConnectionAt G y → (G y).det<0 → (∀ᶠ a in 𝓝 y,(G a).transpose=G a) →
    (∀a b:Ix4,DifferentiableAt ℝ (fun z=>G z a b) y) →
    (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) →
    2*christoffel G y 0 i.succ j.succ=(G y)⁻¹ 0 0*((J+J.transpose) i j-
      chartPartial (fun a=>G a i.succ j.succ) y 0) := by
  intro σ y h ξ J c lor sy gd pos
  let X:=(actualRecoveryTrueProductShift G y).ofLp
  let d:=fun (k a b:Ix4)=>chartPartial (fun z=>G z a b) y k
  let Q:=(G y)⁻¹
  have sd:HasFDerivAt σ restSpatialToSpaceTime x:=rest_time_written_slice_hasFDerivAt t x
  have symh:∀ᶠ a in 𝓝 x,(h a).transpose=h a:=by
    filter_upwards [sd.continuousAt.tendsto.eventually sy] with a ha
    ext k l
    exact congrFun (congrFun ha k.succ) l.succ
  have hd:IsUnit (h x).det:=isUnit_iff_ne_zero.mpr (rest_mass_actual_spacelike_written_block_has_adapted_frame G y c lor sy.self_of_nhds pos).1.ne'
  have lo:ξ x=h x *ᵥ X:=by
    funext k
    exact actual_recovery_the_true_mixed_metric_row_is_the_covariant_spatial_shift_at_every_node G y c lor sy.self_of_nhds pos k
  have s (a b k:Ix4):d k a b=d k b a:=by
    have e:(fun z=>G z a b)=ᶠ[𝓝 y](fun z=>G z b a):=sy.mono (fun _ hz=>congrFun (congrFun hz b) a)
    exact congrArg (fun L:E→L[ℝ]ℝ=>L (eAxis k)) e.fderiv_eq
  have read (a b:Ix4) (k:Ix3):normCutSpatialPartial (fun z=>G (σ z) a b) x k=d k.succ a b:=by
    change fderiv ℝ ((fun z=>G z a b)∘σ) x (endUnitAxis k)=_
    rw [((gd a b).hasFDerivAt.comp x sd).fderiv]
    change fderiv ℝ (fun z=>G z a b) y (restSpatialToSpaceTime (endUnitAxis k))=_
    rw [rest_spatial_to_true_axes]
    rfl
  have sheet (k a b:Ix3):normCutSpatialPartial (fun z=>h z a b) x k=d k.succ a.succ b.succ:=read a.succ b.succ k
  have mix (k a:Ix3):normCutSpatialPartial (fun z=>ξ z a) x k=d k.succ 0 a.succ:=read 0 a.succ k
  let W:=fun k:Ix3=>d i.succ k.succ j.succ+d j.succ k.succ i.succ-d k.succ i.succ j.succ
  have K:(J+J.transpose) i j=d i.succ 0 j.succ+d j.succ 0 i.succ-∑k:Ix3,X k*W k:=by
    have rr:=kn_actual_the_measured_one_form_jet_pairs_twice_with_the_original_spatial_Koszul_jet h ξ x X symh hd lo i j
    dsimp only at rr
    rw [rr,mix,mix]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [sheet,sheet,sheet]
    change X k*(d i.succ j.succ k.succ+d j.succ i.succ k.succ-d k.succ i.succ j.succ)=_
    rw [s j.succ k.succ i.succ,s i.succ k.succ j.succ]
  have inv (k:Ix3):Q 0 k.succ= -(Q 0 0)*X k:=kn_actual_every_mixed_entry_of_the_true_inverse_metric_is_minus_its_00_entry_times_the_actual_shift G y c lor sy.self_of_nhds pos k
  have su:(∑k:Ix3,Q 0 k.succ*W k)= -(Q 0 0)*(∑k:Ix3,X k*W k):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [inv]
    ring
  rw [K]
  change 2*((∑k:Ix4,Q 0 k*(d i.succ k j.succ+d j.succ k i.succ-d k i.succ j.succ))/2)=_
  rw [Fin.sum_univ_succ]
  change 2*((Q 0 0*(d i.succ 0 j.succ+d j.succ 0 i.succ-d 0 i.succ j.succ)+∑k:Ix3,Q 0 k.succ*W k)/2)=_
  rw [su]
  change _=Q 0 0*(d i.succ 0 j.succ+d j.succ 0 i.succ-(∑k:Ix3,X k*W k)-d 0 i.succ j.succ)
  ring

theorem kn_actual_stationarity_and_the_computed_zero_second_form_make_the_full_actual_covariant_shift_jet_Killing
    (G:Cov2) (t:ℝ) (x:SpaceModel):
    let σ:=restTimeWrittenSlice t
    let y:=σ x
    let h:=fun z=>restMassPhysicalSpatialBlock G (σ z)
    let ξ:=fun (z:SpaceModel) (i:Ix3)=>G (σ z) 0 i.succ
    let n:=restMassTrueGraphNormal G
    let J:=actualRecoveryCovectorJet h ξ x
    MetricConnectionAt G y → (G y).det<0 → (∀ᶠ a in 𝓝 y,(G a).transpose=G a) →
    (∀a b:Ix4,DifferentiableAt ℝ (fun z=>G z a b) y) → (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) →
    (∀i j:Ix3,chartPartial (fun z=>G z i.succ j.succ) y 0=0) → secondCoord G σ (n∘σ) x=0 → J+J.transpose=0 := by
  intro σ y h ξ n J c lor sy gd pos still K
  have hd:0<(h x).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G y c lor sy.self_of_nhds pos).1
  have np:0<restMassTrueGraphLapse G y:=(rest_mass_true_graph_normal_really_future_and_unit G y c lor hd).1
  have qn:(G y)⁻¹ 0 0≠0:=(rest_mass_true_graph_inverse_time_negative G y lor hd).ne
  ext i j
  have r:=kn_actual_the_second_form_of_the_actual_original_section_and_its_true_unit_normal_is_lapse_times_the_time_Christoffel_slot G t x c lor hd i j
  change secondCoord G σ (n∘σ) x i j=restMassTrueGraphLapse G y*christoffel G y 0 i.succ j.succ at r
  rw [K] at r
  have z:christoffel G y 0 i.succ j.succ=0:=(mul_eq_zero.mp r.symm).resolve_left np.ne'
  have e:=kn_actual_twice_the_true_time_Christoffel_is_the_original_inverse_time_metric_times_the_native_symmetric_shift_jet_minus_the_native_time_derivative G t x i j c lor sy gd pos
  change 2*christoffel G y 0 i.succ j.succ=(G y)⁻¹ 0 0*((J+J.transpose) i j-chartPartial (fun z=>G z i.succ j.succ) y 0) at e
  rw [z,still,sub_zero,mul_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left qn

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_stationarity_and_the_computed_zero_second_form_make_the_full_actual_covariant_shift_jet_Killing
