import TOD2_FORWARD_KN_ACTUAL_BOTH_ORDERS_OF_THE_GENUINE_SECTION_IMMERSION_JET_IN_AN_ARBITRARY_NONLINEAR_ORIGINAL_KILLING_PRODUCT_ARE_THE_SPATIAL_COL_HA8D985C493_M110
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_HORIZONTAL_CORRECTED_SHAPE_HAS_IDENTICALLY_THE_PHYSICAL_MEAN_CURVATURE_OF_THE_ORIGINAL_SPACELIKE_SECTION_IN_IT_H242003BACC_M104
import integration_tod3.RestActualHarmonicAdaptedTube
import integration_tod3.StationaryActualCoordinateEM
import TOD2_NORM_CURVATURE_RICCI_LINK_R2
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic ChartCovariance StationaryRicci SpinClifford
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
local notation "E" => SpaceTimeModel

theorem kn_actual_for_the_genuine_two_jet_of_the_same_spacelike_slice_in_an_arbitrary_nonlinear_original_product_chart_the_physical_normal_mean_curvature_vanishes_if_and_only_if_the_true_native_inverse_spatial_Gram_trace_of_Kslice_is_zero
    (g G:Cov2) (f:E→E) (Ω:Set E) (op:IsOpen Ω) (fs:ContDiffOn ℝ 2 f Ω) (s:SpaceModel→E) (τ:ℝ) (x:SpaceModel)
    (hx:restTimeWrittenSlice τ x∈Ω) (same:s=ᶠ[𝓝 x](f∘restTimeWrittenSlice τ)) (η:E):
    let y:=restTimeWrittenSlice τ x
    let L:=fderiv ℝ f y
    let h:=restMassPhysicalSpatialBlock G y
    let N:=restMassTrueGraphLapse G y
    let K:=knActualNativeOriginalSliceCoordinateShape G y
    let ds:=fun i:Ix3=>fderiv ℝ s x (endUnitAxis i)
    let hs:SpinRealMatrix:=fun i j=>chartB g (s x) (ds i) (ds j)
    let B:SpinRealMatrix:=fun i j=> -chartB g (s x) η
      (chartGamma g (s x) (ds i) (ds j)+fderiv ℝ (fun z=>fderiv ℝ s z (endUnitAxis j)) x (endUnitAxis i))
    let b:= -chartB g (s x) η (L (eAxis 0))
    G=ᶠ[𝓝 y](actualCoordinatePull f g) → IsUnit (actualChartJacobian f y).det →
    MetricConnectionAt g (f y) → (g (f y)).det<0 → MetricJetAt g (f y) → 0<h.det →
    chartB g (s x) η η= -1 → (∀i:Ix3,chartB g (s x) η (ds i)=0) →
    h=hs ∧ b≠0 ∧ 0<N ∧ N • B=b • K ∧
      (Matrix.trace (hs⁻¹*B)=0 ↔ Matrix.trace (h⁻¹*K)=0):=by
  intro y L h N K ds hs B b eq ju con lor jets hpos unit per
  obtain ⟨s0,cols,hes⟩:=kn_actual_the_genuine_two_jet_of_any_original_physical_section_which_is_the_zero_clock_in_a_Killing_chart_is_exactly_its_three_true_spatial_columns_and_its_full_spatial_Hessian_without_a_linear_chart_assumption f Ω op fs s τ x hx same
  have smooth:ContDiffAt ℝ 2 f y:=fs.contDiffAt (op.mem_nhds hx)
  have fd:DifferentiableAt ℝ f y:=smooth.differentiableAt (by norm_num)
  let Q:=actualCoordinatePull f g
  have atY:G y=Q y:=eq.self_of_nhds
  have gg:(G y).det<0:=by rw [atY];exact actual_coordinatePull_negative_det g f y lor ju
  have np:0<N:=by
    have inv:=rest_mass_true_graph_inverse_time_negative G y gg hpos
    exact inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr inv))
  have gram:h=hs:=by
    ext i j
    change G y i.succ j.succ=chartB g (s x) (ds i) (ds j)
    rw [atY,s0,show ds i=L (eAxis i.succ) from cols i,show ds j=L (eAxis j.succ) from cols j]
    exact actual_coordinatePull_chartB f g y fd i.succ j.succ
  let lambdaN:E→L[ℝ]ℝ:=(chartB g (s x) η).comp L
  have drop(i:Ix3):lambdaN (eAxis i.succ)=0:=by change chartB g (s x) η (L (eAxis i.succ))=0;rw [←cols i];exact per i
  have cov(v:E):lambdaN v=lambdaN (eAxis 0)*v 0:=by
    calc
      _=∑i:Ix4,v i*lambdaN (eAxis i):=by
        conv_lhs=>rw [←sum_smul_eAxis v]
        simp only [map_sum,map_smul,smul_eq_mul]
      _=lambdaN (eAxis 0)*v 0:=by rw [Fin.sum_univ_succ];simp [drop,mul_comm]
  have b0:b≠0:=by
    intro z
    have q0:lambdaN (eAxis 0)=0:=neg_eq_zero.mp z
    obtain ⟨v,vv⟩:=rest_mass_actual_lorentz_pull_forces_actual_coordinate_surjectivity g G f y fd atY gg.ne η
    have q:=cov v
    change chartB g (s x) η (L v)=lambdaN (eAxis 0)*v 0 at q
    rw [show L v=η from vv,q0,zero_mul,unit] at q
    norm_num at q
  have dj(i j k:Ix4):chartPartial (fun v=>G v i j) y k=chartPartial (fun v=>Q v i j) y k:=by
    have ee:(fun v=>G v i j)=ᶠ[𝓝 y](fun v=>Q v i j):=eq.mono fun v ev=>congrFun (congrFun ev i) j
    exact congrArg (fun T:E→L[ℝ]ℝ=>T (eAxis k)) ee.fderiv_eq
  have gam(a i j:Ix4):christoffel G y a i j=christoffel Q y a i j:=by simp only [christoffel,atY,dj]
  have read(i j:Ix3):B i j=b*christoffel G y 0 i.succ j.succ:=by
    have send:=rest_mass_actual_coordinate_full_Christoffel_motion g f y smooth ju con lor.ne.isUnit jets (eAxis i.succ) (eAxis j.succ)
    have through:=cov (chartGamma Q y (eAxis i.succ) (eAxis j.succ))
    change chartB g (s x) η (L (chartGamma Q y (eAxis i.succ) (eAxis j.succ)))=
      lambdaN (eAxis 0)*chartGamma Q y (eAxis i.succ) (eAxis j.succ) 0 at through
    rw [show L (chartGamma Q y (eAxis i.succ) (eAxis j.succ))=_ from send,norm_chartGamma_axes,←gam] at through
    change -chartB g (s x) η (chartGamma g (s x) (ds i) (ds j)+_)=_
    rw [show ds i=L (eAxis i.succ) from cols i,show ds j=L (eAxis j.succ) from cols j,hes i j,s0] at ⊢
    rw [s0] at through
    have br:b= -chartB g (f y) η (L (eAxis 0)):=by change -chartB g (s x) η _=_;rw [s0]
    rw [br]
    change chartB g (f y) η _=chartB g (s x) η (L (eAxis 0))*_ at through
    rw [s0] at through
    linarith only [through]
  have scaled:N • B=b • K:=by
    ext i j
    change N*B i j=b*(N*christoffel G y 0 i.succ j.succ)
    rw [read];ring
  have price:=congrArg (fun A:SpinRealMatrix=>Matrix.trace (h⁻¹*A)) scaled
  change Matrix.trace (h⁻¹*(N • B))=Matrix.trace (h⁻¹*(b • K)) at price
  rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul] at price
  change N*Matrix.trace (h⁻¹*B)=b*Matrix.trace (h⁻¹*K) at price
  refine ⟨gram,b0,np,scaled,?_⟩
  rw [←gram]
  constructor
  · intro zero
    exact (mul_eq_zero.mp (by rw [←price,zero,mul_zero] : b*Matrix.trace (h⁻¹*K)=0)).resolve_left b0
  · intro zero
    exact (mul_eq_zero.mp (by rw [price,zero,mul_zero] : N*Matrix.trace (h⁻¹*B)=0)).resolve_left np.ne'
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_for_the_genuine_two_jet_of_the_same_spacelike_slice_in_an_arbitrary_nonlinear_original_product_chart_the_physical_normal_mean_curvature_vanishes_if_and_only_if_the_true_native_inverse_spatial_Gram_trace_of_Kslice_is_zero
