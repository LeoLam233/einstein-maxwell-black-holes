import TOD2_FORWARD_KN_ACTUAL_THE_FOUR_PHYSICAL_CARTESIAN_TENSOR_COLUMNS_READ_THE_LITERAL_DIMENSIONFUL_LATITUDE_INVERSE_M26
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_HODGE_GLOBAL_EVEN_AT_POLES_R4_M4

/-! The nonpolar inverse identifies an actual smooth spacetime
tensor everywhere in the native KN exterior, not only in a local
axis-free room: exact matrix cancellation on the original chart,
then density in the entire four-dimensional regular exterior. -/
namespace EMClassification.KNConverse
open Set Function Filter Topology TopologicalSpace ConverseGlue Tod4 Tod3.ChartCovariance
open scoped ContDiff Manifold Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
local notation "E" => SpaceTimeModel

theorem kn_actual_equal_latitude_pull_of_two_continuous_true_native_fields_identifies_them_everywhere
    (P:Parameters) (F G:Cov2)
    (FC:∀i j,ContinuousOn (fun z=>F z i j) (knActualShiftedFourCartesianOpen P:Set E))
    (GC:∀i j,ContinuousOn (fun z=>G z i j) (knActualShiftedFourCartesianOpen P:Set E))
    (read:∀x:knActualNativeQRoom (knExteriorOpenRadial P),
      actualCoordinatePull (knActualQToShiftedCartesian P) F x.val=actualCoordinatePull (knActualQToShiftedCartesian P) G x.val):
    ∀y:knActualShiftedFourCartesianOpen P,F y.val=G y.val := by
  let U:=knActualShiftedFourCartesianOpen P
  let X:=KNExteriorCarrier P
  let N:Set X:={x| |x.2.2.val 2|<1}
  let b:=knActualCartesianWrite P
  let f:=fun x:X=>(b x).val
  let h:=knActualQToShiftedCartesian P
  have fC:Continuous f:=continuous_subtype_val.comp b.continuous
  have r (x:X) (hx:x∈N):F (f x)=G (f x):=by
    obtain ⟨w,rfl⟩:=kn_actual_native_Q_reaches_every_original_nonpolar_stationary_point (knExteriorOpenRadial P) x hx
    let J:=actualChartJacobian h w.val
    obtain ⟨Y,unit,_,_⟩:=kn_actual_dimensionful_cartesian_metric_and_signed_Maxwell_pencil_have_exact_latitude_coordinate_pulls P 0 0 w
    have u:IsUnit J.det:=unit
    have ut:IsUnit J.transpose.det:=by rwa [Matrix.det_transpose]
    have e:J.transpose*F (h w.val)*J=J.transpose*G (h w.val)*J:=read w
    have c:=congrArg (fun V:FourMatrix=>J.transpose⁻¹*V*J⁻¹) e
    have left (T:FourMatrix):J.transpose⁻¹*(J.transpose*T*J)*J⁻¹=T:=by
      rw [←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ut,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ u,Matrix.mul_one]
    rw [left,left] at c
    rw [show h w.val=f (knActualNativeQProductMap (knExteriorOpenRadial P) w) from Y] at c
    exact c
  have dense:Dense N:=kn_actual_native_nonpolar_is_dense_at_every_true_radius (knExteriorOpenRadial P)
  intro y
  ext i j
  have cF:Continuous (fun x:X=>F (f x) i j):=continuous_iff_continuousAt.mpr (fun x=>
    (show ContinuousAt (fun w:E=>F w i j) (f x) from (FC i j).continuousAt (U.isOpen.mem_nhds (b x).property)).comp (show ContinuousAt f x from fC.continuousAt))
  have cG:Continuous (fun x:X=>G (f x) i j):=continuous_iff_continuousAt.mpr (fun x=>
    (show ContinuousAt (fun w:E=>G w i j) (f x) from (GC i j).continuousAt (U.isOpen.mem_nhds (b x).property)).comp (show ContinuousAt f x from fC.continuousAt))
  have sub:N⊆{z:X|F (f z) i j=G (f z) i j}:=fun x hx=>congrArg (fun T:FourMatrix=>T i j) (r x hx)
  have closed:IsClosed {z:X|F (f z) i j=G (f z) i j}:=isClosed_eq cF cG
  have endpt:=closure_minimal sub closed (dense (b.symm y))
  change F (f (b.symm y)) i j=G (f (b.symm y)) i j at endpt
  rwa [show f (b.symm y)=y.val from congrArg Subtype.val (b.apply_symm_apply y)] at endpt

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_equal_latitude_pull_of_two_continuous_true_native_fields_identifies_them_everywhere
