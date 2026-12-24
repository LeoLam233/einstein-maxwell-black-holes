import TOD2_FORWARD_KN_ACTUAL_THE_DEVELOPED_GERM_OF_THE_TRUE_NONPOLAR_BACKROOM_PRODUCES_ITS_OWN_DIFFERENTIABLE_AND_INJECTIVE_SPATIAL_JACOBIAN_M41
import TOD2_C30R_ACTUAL_THE_TRUE_ORIGINAL_KILLING_COLUMN_AND_GENERATED_SHELL_CHART_FIX_ONE_GLOBAL_PHYSICAL_HODGE_HANDEDNESS_ON_ALL_ANGLES_BEFORE_USING_ANY_NONZERO_FIELD_OR_AXIAL_SAMPLE_M304

/-! Calculate the physical orientation of the mass-scaled polar chart used by BOTH fields. The determinant explicitly includes the measured radial expansion, both angular derivatives and the actual fixed Cartesian frame. Its sign cancels the original orientation of the unmarked developing chart, even if no electromagnetic component is available to choose a hand. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4 SpinClifford SpinEnd RestHarmonic PairedGeometry ChartCovariance SpatialChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 14500000
local notation "E" => SpaceTimeModel

theorem kn_actual_explicit_mass_scaled_nonpolar_development_has_its_true_signed_spatial_determinant_from_the_one_physical_rotation_three_angular_columns_and_radial_lapse
    (c y:SpaceModel) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (l d:ℝ) (dn:0≤d) (rd:d<y 0-1):
    let f:=fun z:SpaceModel=>c+l • R (knActualDimensionlessConePolarVector d z)
    let O:=actualSpatialTransferMatrix R.toContinuousLinearEquiv.toContinuousLinearMap
    let rad:=knActualUnitRoundConeRadius d (y 0)
    let N:=knActualUnitRoundLapse d (y 0)
    DifferentiableAt ℝ f y ∧
      (∀v:SpaceModel,fderiv ℝ f y v=l • R (knActualDimensionlessPolarVelocity d y v)) ∧
      (SpatialChartCovariance.actualChartJacobian f y).det=O.det*((l*rad)^3/N*Real.sin (y 1)):=by
  intro f O rad N
  let P:=fun z:SpaceModel=>R (knActualDimensionlessConePolarVector d z)
  have pG:P=ᶠ[𝓝 y](fun z=>0+R (knActualDimensionlessConePolarVector d z)):=by
    exact Eventually.of_forall fun z=>(zero_add (P z)).symm
  have ps:=kn_actual_normalized_original_polar_development_is_differentiable_from_its_true_radial_and_angular_germ P R 0 y d dn rd pG
  have fD:HasFDerivAt f (l • fderiv ℝ P y) y:=(ps.hasFDerivAt.const_smul l).const_add c
  have jet(v:SpaceModel):fderiv ℝ f y v=l • R (knActualDimensionlessPolarVelocity d y v):=by
    rw [fD.fderiv,_root_.smul_apply,kn_actual_original_forward_development_germ_has_the_same_frame_center_and_true_polar_jacobian P R 0 y d ps dn rd pG v]
  refine ⟨fD.differentiableAt,jet,?_⟩
  let n:=actualRoundAngularPoint (y 1) (y 2)
  let A:=actualRoundAngularTheta (y 1) (y 2)
  let B:=actualRoundAngularPhi (y 1) (y 2)
  let G:=actualRecoveryThreeColumns n A B
  let Dv:Ix3→ℝ:=![rad/N,rad,rad]
  have cols(j:Ix3):knActualDimensionlessPolarVelocity d y (endUnitAxis j)=Dv j • WithLp.toLp 2 (fun i=>G i j):=by
    ext i
    fin_cases j <;>
      simp [knActualDimensionlessPolarVelocity,endUnitAxis,Dv,G,actualRecoveryThreeColumns,n,A,B,rad,N,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have jac:SpatialChartCovariance.actualChartJacobian f y=l • ((O*G)*Matrix.diagonal Dv):=by
    ext i j
    rw [SpatialChartCovariance.actual_axis_jacobian f y fD.differentiableAt,jet,cols,map_smul,Matrix.smul_apply,Matrix.mul_diagonal]
    let w:SpaceModel:=WithLp.toLp 2 (fun a=>G a j)
    have eq:R w i=(O*G) i j:=by
      have mv:=congrFun (actual_spatial_transfer_vector R.toContinuousLinearEquiv.toContinuousLinearMap w) i
      change (∑k:Ix3,O i k*G k j)=R w i at mv
      exact mv.symm
    change l*(Dv j*R w i)=l*((O*G) i j*Dv j)
    rw [eq,mul_comm (Dv j)]
  have dg:G.det=Real.sin (y 1):=actual_round_angular_oriented_volume _ _
  rw [jac,Matrix.det_smul,Matrix.det_mul,Matrix.det_mul,dg,Matrix.det_diagonal]
  change l^3*(O.det*Real.sin (y 1)*(∏i:Ix3,Dv i))=_
  rw [Fin.prod_univ_three]
  change l^3*(O.det*Real.sin (y 1)*(rad/N*rad*rad))=_
  ring

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_true_stationary_Killing_oriented_shell_section_in_the_one_mass_scaled_polar_chart_has_positive_original_spacetime_Hodge_sign_on_the_entire_off_axis_room_even_in_vacuum
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside)
    (s t:SpaceModel→M) (c y:SpaceModel) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (l d ε:ℝ)
    (lp:0<l) (dn:0≤d) (rd:d<y 0-1) (angle:y 1∈Ioo 0 Real.pi)
    (hand:ε=1 ∨ ε= -1) (frame:(actualSpatialTransferMatrix R.toContinuousLinearEquiv.toContinuousLinearMap).det=ε):
    let f:=fun z:SpaceModel=>c+l • R (knActualDimensionlessConePolarVector d z)
    ContMDiffAt NativeSpaceModel STModel ∞ t (f y) → s=ᶠ[𝓝 y](t∘f) →
    restMassActualNativeSectionPointSign H o t (f y)=ε →
    restMassActualNativeSectionPointSign H o s y=1:=by
  intro f smooth same sign
  let N:=knActualUnitRoundLapse d (y 0)
  let rad:=knActualUnitRoundConeRadius d (y 0)
  have np:0<N:=(kn_actual_explicit_radius_lapse_and_parallel_electric_log_have_their_same_actual_radial_derivatives d (y 0) dn rd).1
  have rp:0<rad:=div_pos (add_pos (dn.trans_lt rd) np) (actual_round_lapse_scale_positive d)
  have sp:0<Real.sin (y 1):=Real.sin_pos_of_pos_of_lt_pi angle.1 angle.2
  have v:0<(l*rad)^3/N*Real.sin (y 1):=mul_pos (div_pos (pow_pos (mul_pos lp rp) 3) np) sp
  obtain ⟨ds,_,det⟩:=kn_actual_explicit_mass_scaled_nonpolar_development_has_its_true_signed_spatial_determinant_from_the_one_physical_rotation_three_angular_columns_and_radial_lapse c y R l d dn rd
  have use:=kn_actual_one_original_stationary_column_and_the_three_physical_section_columns_transform_the_true_induced_Hodge_sign_by_the_actual_signed_determinant_of_any_smooth_spatial_rechart_at_that_event H o s t f y smooth ds same
  rw [use,sign,det,frame,rest_mass_actual_det_orientation_product]
  have one:restMassActualDetOrientation ((l*rad)^3/N*Real.sin (y 1))=1:=by rw [restMassActualDetOrientation,abs_of_pos v,div_self v.ne']
  rw [one,mul_one]
  rcases hand with ep|en
  · norm_num [ep,restMassActualDetOrientation]
  · norm_num [en,restMassActualDetOrientation]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_explicit_mass_scaled_nonpolar_development_has_its_true_signed_spatial_determinant_from_the_one_physical_rotation_three_angular_columns_and_radial_lapse
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_stationary_Killing_oriented_shell_section_in_the_one_mass_scaled_polar_chart_has_positive_original_spacetime_Hodge_sign_on_the_entire_off_axis_room_even_in_vacuum
