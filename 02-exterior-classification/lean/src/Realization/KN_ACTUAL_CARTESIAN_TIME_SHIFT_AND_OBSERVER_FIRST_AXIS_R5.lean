
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_WRITTEN_METRIC_PHYSICAL_PULL_R3
import TOD2_REALIZATION_KN_ACTUAL_OBSERVER_CURVE_TRUE_SLOTS_R10
import TOD2_REALIZATION_KN_ACTUAL_GLUED_STATIONARY_ACTION_R2
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_SPATIAL_JETS_RESTRICT_AFFINE_R3
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_EXTERIOR_GLOBAL_HYPERBOLICITY_R9

/-! These are the actual time shifts and observer cone in the one
shifted Cartesian model of the original exterior. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "E" => SpaceTimeModel

def knActualCartesianTimeShift (P:Parameters) (t:ℝ) (z:knActualShiftedFourCartesianOpen P) :
    knActualShiftedFourCartesianOpen P:=
  ⟨z.val+t • eAxis 0,by
    change outer P-P.M<‖knActualCartesianSpatialCL (z.val+t • eAxis 0)‖
    rw [map_add,map_smul,(kn_actual_cartesian_projection_of_same_axes 0 (0:SpaceModel) 0).1,
      smul_zero,add_zero]
    exact z.property⟩

theorem kn_actual_native_Cartesian_time_shift_intertwines_BL (P:Parameters) (t:ℝ)
    (z:knActualShiftedFourCartesianOpen P) :
    (knActualCartesianWrite P).symm (knActualCartesianTimeShift P t z)=
      knOriginalExteriorTimeShift P t ((knActualCartesianWrite P).symm z) := by
  have T (i:Ix3):axisRead i.succ (eAxis 0)=0:=by simp [axisRead,eAxis]
  have K : knActualCartesianSpatialCL (z.val+t • eAxis 0)=knActualCartesianSpatialCL z.val:=by
    apply PiLp.ext
    intro i
    change (axisRead i.succ) (z.val+t • eAxis 0)=(axisRead i.succ) z.val
    simp only [map_add,map_smul,T,smul_zero,add_zero]
  have L : axisRead 0 (z.val+t • eAxis 0)=axisRead 0 z.val+t:=by simp [axisRead,eAxis]
  have L₀:=kn_actual_Cartesian_write_reads_time_radius_sphere P z
  have L₁:=kn_actual_Cartesian_write_reads_time_radius_sphere P (knActualCartesianTimeShift P t z)
  apply Prod.ext
  · exact L₁.1.trans (L.trans (congrArg (·+t) L₀.1.symm))
  · apply Prod.ext
    · apply Subtype.ext
      exact L₁.2.1.trans ((congrArg (fun x:SpaceModel=>‖x‖+P.M) K).trans L₀.2.1.symm)
    · apply Subtype.ext
      exact L₁.2.2.trans ((congrArg (fun x:SpaceModel=>WithLp.ofLp (‖x‖⁻¹ • x)) K).trans L₀.2.2.symm)

set_option backward.isDefEq.respectTransparency false in
theorem kn_actual_native_Cartesian_time_shift_velocity_is_exact_first_column
    (P:Parameters) (z:knActualShiftedFourCartesianOpen P) :
    ContMDiff RModel STModel ∞ (fun t=>knActualCartesianTimeShift P t z)∧
    knActualCartesianTimeShift P 0 z=z∧
    (velocity (fun t=>knActualCartesianTimeShift P t z) 0:E)=eAxis 0 := by
  let U:=knActualShiftedFourCartesianOpen P
  let f:=fun t=>knActualCartesianTimeShift P t z
  have T₀:f 0=z:=Subtype.ext (by change z.val+(0:ℝ) • eAxis 0=z.val; simp)
  have Fs:ContMDiff RModel STModel ∞ f:=by
    apply (ContMDiff.subtypeVal_comp_iff U f).mp
    exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  refine ⟨Fs,T₀,?_⟩
  let L:=fun t:ℝ=>z.val+t • eAxis 0
  have D : HasDerivAt L (eAxis 0) 0:=by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (eAxis 0)).const_add z.val
  have Q:(mfderiv RModel STModel L 0 (1:ℝ):E)=eAxis 0:=by
    rw [mfderiv_eq_fderiv]
    rw [D.hasFDerivAt.fderiv]
    exact one_smul ℝ (eAxis 0)
  have Fd:MDifferentiableAt RModel STModel f 0:=Fs.contMDiffAt.mdifferentiableAt (by simp)
  have Sd:MDifferentiableAt STModel STModel (Subtype.val:U→E) (f 0):=
    (contMDiff_subtype_val (I:=STModel) (U:=U) (n:=∞)).contMDiffAt.mdifferentiableAt (by simp)
  have P₀:=mfderiv_comp_apply (0:ℝ) Sd Fd (show TangentSpace RModel (0:ℝ) from (1:ℝ))
  change (mfderiv RModel STModel L 0 (1:ℝ):E)=
    (mfderiv STModel STModel (Subtype.val:U→E) (f 0) (mfderiv RModel STModel f 0 (1:ℝ)):E) at P₀
  have K:=actual_euclidean_open_subtype_inclusion_derivative_is_true_identity U (f 0) (mfderiv RModel STModel f 0 (show TangentSpace RModel (0:ℝ) from (1:ℝ)))
  exact (P₀.trans K).symm.trans Q

theorem kn_actual_future_BL_vector_read_in_Cartesian_has_exact_positive_time_sign
    (P:Parameters) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
    let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let a:=(knActualCartesianWrite P).symm
    ∀z:knActualShiftedFourCartesianOpen P,∀u:E,
      FutureCausal (knActualNativeBLMetric P) (knActualNativeBLObserver P) (a z)
        (mfderiv STModel STModel a z u)↔
      knActualNativeBLMetric P (a z) (mfderiv STModel STModel a z u) (mfderiv STModel STModel a z u)≤0∧
        0<axisRead 0 u := by
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
  let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀z:knActualShiftedFourCartesianOpen P,∀u:E,_
  intro z u
  let a:=(knActualCartesianWrite P).symm
  let p:=a z
  let v:TVec p:=mfderiv STModel STModel a z u
  let _ : IsManifold STModel ∞ (KNExteriorCarrier P):=kn_actual_original_exterior_has_published_four_axis_manifold P
  let c:=fun w:ℝ×KNExteriorCarrier P=>knActualBLObserverCurve P w.2 w.1
  obtain ⟨Cs,_⟩:=actual_smooth_joint_family_slice_and_continuous_native_velocity c
    (kn_actual_native_observer_curve_jointly_smooth P) (kn_actual_BL_observer_curve_starts_at_same_original_point P)
  have observer:=kn_actual_manifold_BL_observer_has_its_own_true_slots P p
    ((Cs p).contMDiffAt.mdifferentiableAt (by simp))
    (fun i=>(kn_actual_native_observations_smooth_in_published_atlas P i).contMDiffAt.mdifferentiableAt (by simp))
  have D := kn_actual_same_Cartesian_inverse_five_true_BL_tangent_slots P z u
  have W : (knActualNativeBLVelocity P p v).1.1=axisRead 0 u:=congrArg (fun x:KNModelVelocity=>x.1.1) D
  have N : actualSphereSquare p.2.2.val=1:=by
    simpa only [actualSphereSquare,spatialDot,Fin.sum_univ_three,←pow_two] using p.2.2.property
  obtain ⟨K₀,K⟩:=kn_actual_BL_observer_is_true_negative_clock_pairing P p.2.1.val p.2.2.val
    (knActualNativeBLVelocity P p v) N p.2.1.property
  have Pair : knActualNativeBLMetric P p v (knActualNativeBLObserver P p)=
      -(radialDelta P p.2.1.val*sigma P p.2.1.val (actualAxisSquare p.2.2.val)/
        azimuthB P p.2.1.val (actualAxisSquare p.2.2.val))*axisRead 0 u:=by
    change knActualWholeSphereExteriorBilinear (radialA P p.2.1.val) P.spin (radialDelta P p.2.1.val)
      p.2.2.val (knActualNativeBLVelocity P p v)
      (knActualNativeBLVelocity P p (knActualNativeBLObserver P p))=_
    rw [observer,←W]
    exact K
  change (knActualNativeBLMetric P p v v≤0∧knActualNativeBLMetric P p v (knActualNativeBLObserver P p)<0)↔_
  rw [Pair]
  constructor
  · rintro ⟨L,F⟩
    refine ⟨L,?_⟩
    by_contra! H
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr K₀.le) H)) F
  · rintro ⟨L,T⟩
    exact ⟨L,mul_neg_of_neg_of_pos (neg_lt_zero.mpr K₀) T⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_Cartesian_time_shift_intertwines_BL
#print axioms EMClassification.KNConverse.kn_actual_native_Cartesian_time_shift_velocity_is_exact_first_column
#print axioms EMClassification.KNConverse.kn_actual_future_BL_vector_read_in_Cartesian_has_exact_positive_time_sign
