import TOD2_FORWARD_KN_ACTUAL_ANY_TWO_FAR_ANGULAR_CHARTS_ON_THE_SAME_COMPACT_KN_SHELL_HAVE_EQUAL_TRUE_FLUX_M24
import TOD2_FORWARD_KN_ACTUAL_GENUINE_SIGNED_CARTESIAN_SPHERE_EVALUATES_BOTH_REAL_CHARGES_IN_THE_FIVE_NATIVE_SLOTS_M24

/-! The orientation sign enters the actual double integral just once.
The same theorem is used on F(q,s) and on its genuine dual F(-s,q). -/
namespace EMClassification.KNConverse
open Set Filter Function MeasureTheory Metric ConverseGlue Tod3.Recovery Tod3.SpinClifford Tod3.ChartCovariance MPCenters
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
local notation "E" => SpaceTimeModel
local notation "L" => actualSphereHomotopySpatialInclusion
local notation "π₃" => actualSingleCoulombSpatialProjection

theorem kn_actual_true_KN_cartesian_pencil_on_a_signed_round_model_sphere_returns_its_measured_oriented_charge
    (P:Parameters) (q s r:ℝ) (r0:0<r) (rh:outer P-P.M<r)
    (a b c:ℝ) (ha:a=1∨a= -1) (hb:b=1∨b= -1) (hc:c=1∨c= -1)
    (dn:∀x,‖actualNativeCoframeVector (knActualThreeCartesianSigns a b c) x‖=‖x‖):
    knActualEndReadFlux r (fun _=>0) (actualNativeCoframeVector (knActualThreeCartesianSigns a b c))
      (knActualCartesianWrittenFaraday P q s)=a*b*c*s := by
  let K:=actualNativeCoframeVector (knActualThreeCartesianSigns a b c)
  let H:=knActualEndReadSphere r (fun _=>0) K
  let J:=(L).comp (K.comp π₃)
  let f:=actualSphereHomotopyWrittenMap (fun _=>0) (fun _=>r)
  have fs:=original_actual_angular_homotopy_is_smooth (fun _=>0) (fun _=>r) contDiff_const contDiff_const
  have gs:ContDiff ℝ ∞ (J∘f):=J.contDiff.comp fs
  have hs:ContDiff ℝ ∞ H:=kn_actual_end_sphere_is_globally_smooth_as_an_angular_parametrization r _ _
    (fun _ _=>contDiffAt_const) (fun _ _=>K.contDiff.contDiffAt)
  have fx (t φ:ℝ):f (actualAngularParameters t φ 0)=L (r • angularDirection t φ):=by
    change L (0+r • angularDirection t φ)=_
    rw [zero_add]
  have jv (x:SpaceModel):J (L x)=L (K x):=by
    change L (K (π₃ (L x)))=_
    rw [mp_actual_angular_spatial_coordinate_projection_is_original]
  have reg (t φ:ℝ):H (actualAngularParameters t φ 0)=(J∘f) (actualAngularParameters t φ 0):=by
    rw [show H=knActualEndReadSphere r (fun _=>0) K from rfl,kn_actual_end_sphere_reads_its_two_physical_angular_functions_at_any_parameter,
      Function.comp_apply,fx,jv,zero_smul,zero_add]
  let B:=knActualCartesianWrittenFaraday P q s
  have eq:=actual_recovery_equal_original_sphere_parametrizations_keep_true_flux B H (J∘f) hs gs 0 0 reg
  have point (t φ:ℝ):actualCoordinatePull (J∘f) B (actualAngularParameters t φ 0) 1 2=
      knActualNativeDyonicPolarDensity (a*b*P.spin) (r+P.M) q (a*b*c*s) t φ:=by
    let z:=actualAngularParameters t φ 0
    have df (u:E):fderiv ℝ (J∘f) z u=J (fderiv ℝ f z u):=by
      rw [fderiv_comp z J.differentiableAt (fs.differentiable (by simp) z),J.fderiv]
      rfl
    obtain ⟨col₁,col₂,_⟩:=original_actual_angular_homotopy_three_true_columns (fun _=>0) (fun _=>r) contDiff_const contDiff_const t φ 0
    change actualCoordinatePull (J∘f) B z 1 2=_
    rw [mp_actual_angular_coordinate_pull_two_rows_in_true_columns _ _ gs,Function.comp_apply,df,df,fx,jv,col₁,col₂,jv,jv]
    exact kn_actual_real_signed_cartesian_sphere_density_is_the_entire_field_on_the_signed_original_angular_columns P q s r t φ r0 rh a b c ha hb hc dn
  change (4*Real.pi)⁻¹*(∫t in (0:ℝ)..Real.pi,∫φ in (0:ℝ)..2*Real.pi,actualCoordinatePull H B (actualAngularParameters t φ 0) 1 2)=_
  rw [eq]
  simp_rw [point]
  exact kn_actual_same_native_dyonic_polar_density_flux _ _ _ _ (add_pos r0 P.mass_pos)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_true_KN_cartesian_pencil_on_a_signed_round_model_sphere_returns_its_measured_oriented_charge
