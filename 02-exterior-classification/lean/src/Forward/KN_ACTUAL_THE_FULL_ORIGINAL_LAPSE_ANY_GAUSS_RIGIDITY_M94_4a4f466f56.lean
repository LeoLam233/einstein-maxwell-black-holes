import TOD2_FORWARD_KN_ACTUAL_ZERO_TRANSLATION_OF_THE_TRUE_COVARIANT_METRIC_PRODUCES_THE_BILINEAR_KILLING_EQUATION_FOR_THE_GENUINE_TIME_AXIS_AND_EVERY_ARBITRARY_VELOCITY_M45
import TOD2_FORWARD_KN_ACTUAL_A_SINGLE_GENUINE_DIRAC_SLOT_MEASURES_THE_ORIGINAL_TRANSFORMED_SHAPE_BOTH_MAXWELL_FIELDS_AND_SECTION_CURVATURE_WITHOUT_A_HCC23154665_M90
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry SwitchedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_full_native_lapse_differential_measures_the_true_Killing_exterior_and_the_ordinary_nonzero_original_slice_second_form_applied_to_the_same_physical_shift
    (G:Cov2) (Ω:Set E) (O:IsOpen Ω) (y:E) (hy:y∈Ω) (c:MetricConnectionAt G y)
    (st:∀i j,translationInvariantOn (eAxis 0) (fun a=>G a i j) Ω) (i:Ix3):
    let n:=restMassTrueGraphNormal G
    let N:=restMassTrueGraphLapse G
    let K:=knActualNativeOriginalSliceCoordinateShape G y
    let X:=actualRecoveryTrueProductShift G y
    DifferentiableAt ℝ n y →
    (∀ᶠ a in 𝓝 y,chartB G a (n a) (n a)= -1 ∧ ∀k:Ix4,chartB G a (n a) (eAxis k)=if k=0 then -N a else 0) →
    chartPartial N y i.succ= -chartB (writtenKillingTwo G (fun _=>eAxis 0)) y (eAxis i.succ) (n y)/2-matrixAt K X.ofLp i:=by
  intro n N K X nd normal
  let v:=eAxis i.succ
  let C:=normChartNabla G n y v
  have zeroDeriv (f:E→ℝ) (a:ℝ) (e:f=ᶠ[𝓝 y](fun _=>a)):fderiv ℝ f y v=0:=by
    rw [e.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) a y).fderiv,zero_apply]
  have pn:=kn_actual_original_metric_compatibility_differentiates_any_true_pair_of_spacetime_vector_fields G y c n n nd nd v
  have nn:chartB G y C (n y)=0:=by
    have z:=zeroDeriv _ (-1) (normal.mono (fun _ a=>a.1))
    rw [pn,c.symm (n y) (normChartNabla G n y v)] at z
    change chartB G y C (n y)+chartB G y C (n y)=0 at z
    linarith only [z]
  have lower (u:E):chartB G y (n y) u= -N y*u 0:=by
    let L:=chartB G y (n y)
    change L u=_
    conv_lhs => rw [←sum_smul_eAxis u,map_sum]
    simp only [map_smul,smul_eq_mul]
    change (∑k:Ix4,u k*chartB G y (n y) (eAxis k))=_
    simp [normal.self_of_nhds.2,mul_comm]
  have sp (j:Ix3):chartB G y C (eAxis j.succ)=K i j:=by
    have e:(fun a=>chartB G a (n a) (eAxis j.succ))=ᶠ[𝓝 y](fun _=>0):=normal.mono (fun a ha=>by simpa only [Fin.succ_ne_zero,ite_false] using ha.2 j.succ)
    have z:=zeroDeriv _ 0 e
    have r:=kn_actual_original_metric_compatibility_differentiates_any_true_pair_of_spacetime_vector_fields G y c n (fun _=>eAxis j.succ) nd (differentiableAt_const _) v
    have g:normChartNabla G (fun _=>eAxis j.succ) y v=chartGamma G y v (eAxis j.succ):=by
      unfold normChartNabla
      rw [(hasFDerivAt_const (𝕜:=ℝ) (eAxis j.succ) y).fderiv,zero_apply,zero_add]
    rw [r,g,lower] at z
    change chartB G y C (eAxis j.succ)+ -N y*(chartGamma G y (eAxis i.succ) (eAxis j.succ) 0)=0 at z
    rw [norm_chartGamma_axes] at z
    change chartB G y C (eAxis j.succ)=N y*christoffel G y 0 i.succ j.succ
    linarith only [z]
  have scale:N y*n y 0=1:=by have h:=(lower (n y)).symm.trans normal.self_of_nhds.1;linarith only [h]
  have t0:chartB G y C (eAxis 0)=matrixAt K X.ofLp i:=by
    let L:=chartB G y C
    have e:L (n y)=∑k:Ix4,n y k*L (eAxis k):=by
      conv_lhs => rw [←sum_smul_eAxis (n y),map_sum]
      simp only [map_smul,smul_eq_mul]
    change chartB G y C (n y)=∑k:Ix4,n y k*chartB G y C (eAxis k) at e
    rw [nn,Fin.sum_univ_succ] at e
    simp_rw [sp] at e
    have eq:n y 0*chartB G y C (eAxis 0)= -(∑j:Ix3,n y j.succ*K i j):=by linarith only [e]
    calc
      _=N y*(n y 0*chartB G y C (eAxis 0)):=by rw [←mul_assoc,scale,one_mul]
      _=_:=by
        rw [eq]
        change N y*(-∑j:Ix3,n y j.succ*K i j)=∑j:Ix3,K i j*(-N y*n y j.succ)
        simp only [Fin.sum_univ_three];ring
  have clock:(fun z=>chartB G z (n z) (eAxis 0))=ᶠ[𝓝 y](fun z=> -N z):=normal.mono (fun _ ha=>by simpa only [ite_true] using ha.2 0)
  have de:=congrArg (fun d:E→L[ℝ]ℝ=>d v) clock.fderiv_eq
  change fderiv ℝ (fun z=>chartB G z (n z) (eAxis 0)) y v=fderiv ℝ (fun z=> -N z) y v at de
  rw [kn_actual_original_metric_compatibility_differentiates_any_true_pair_of_spacetime_vector_fields G y c n (fun _=>eAxis 0) nd (differentiableAt_const _) v,fderiv_fun_neg] at de
  change chartB G y C (eAxis 0)+chartB G y (n y) (normChartNabla G (fun _=>eAxis 0) y v)= -(chartPartial N y i.succ) at de
  rw [t0,c.symm (n y) _] at de
  have hk:=kn_actual_the_time_axis_of_a_genuinely_stationary_original_box_satisfies_the_Killing_equation_for_all_tangent_vectors G Ω O y hy c st
  have k:=actual_writtenKillingTwo_on_real_mixed_directions G (fun _=>eAxis 0) y v (n y) c (differentiableAt_const _) hk
  change chartPartial N y i.succ= -chartB (writtenKillingTwo G (fun _=>eAxis 0)) y v (n y)/2-matrixAt K X.ofLp i
  linarith only [de,k]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_full_native_lapse_differential_measures_the_true_Killing_exterior_and_the_ordinary_nonzero_original_slice_second_form_applied_to_the_same_physical_shift
