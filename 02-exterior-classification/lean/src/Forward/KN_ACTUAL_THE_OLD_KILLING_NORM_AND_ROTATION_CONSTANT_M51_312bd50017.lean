import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_PRESCRIBED_PRIMITIVE_IS_MINUS_D_TIMES_THE_COVARIANT_SHIFT_ON_THE_TRUE_ROTATING_SECTION_WITH_NO_METRIC_CONNECTION_OR_FORM_INPUT_M39
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_RADIAL_AND_AXIAL_COORDINATES_ARE_THE_PARTS_OF_THE_SAME_REGISTERED_SECOND_POTENTIAL_AND_DETERMINE_U_EVEN_AT_ZERO_CHARGE_M39
import integration_tod3.StationaryActualMovedKillingRead

/-! The exact C30R length balance is calculated from g and the two
original Ernst scalars. Neither a normalized shift square nor its
behavior on the chosen inner sequence is an input. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryTransform StationaryRicci ChartCovariance PairedGeometry StationaryRotation KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_original_two_complex_potentials_read_the_old_stationary_norm_divided_by_the_same_denominator
    (U Φ:ℂ) (un:U≠0):
    let V:= -(1-U)/U
    ((1:ℝ)-2*U.re+Complex.normSq Φ)/(Complex.normSq U)=
      (-V.re)^2+V.im^2+Complex.normSq (Φ/U)-1:=by
  intro V
  have ev:V*U=U-1:=by change (-(1-U)/U)*U=U-1;field_simp;ring
  have eΦ:(Φ/U)*U=Φ:=div_mul_cancel₀ Φ un
  have vs:=congrArg Complex.normSq ev
  have ps:=congrArg Complex.normSq eΦ
  rw [Complex.normSq_mul] at vs ps
  have dif:Complex.normSq (U-1)=1-2*U.re+Complex.normSq U:=by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero]
    ring
  rw [dif] at vs
  have parts:(-V.re)^2+V.im^2=Complex.normSq V:=by rw [Complex.normSq_apply];ring
  rw [parts]
  apply (div_eq_iff (Complex.normSq_pos.mpr un).ne').mpr
  linarith only [vs,ps]

theorem kn_actual_genuine_regular_Ernst_chart_identifies_the_length_of_the_original_shift_and_both_rotating_scalar_balances_without_an_external_norm_registration
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (safe:∀z∈Ω,0<1+g z 0 0) (y:E) (hy:y∈Ω):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _=>w) (Real.pi/2)
    let h:=restMassPhysicalSpatialBlock G y
    let X:=actualRecoveryTrueProductShift G y
    let N:=restMassTrueGraphLapse G y
    let f:=stationaryNorm (g y) stationTime
    let V:=knActualOriginalReducedSecondPotential Er y
    let p:= -V.re
    let b:=V.im
    (∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v) →
    endMatrixPair h X X=N^2-f/D y ∧
      f/D y=p^2+b^2+Complex.normSq (Φ y/U y)-1 ∧
      endMatrixPair h X X+b^2+Complex.normSq (Φ y/U y)+(p^2-N^2)=1:=by
  intro U D w G h X N f V p b pos
  have un:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P y hy (safe y hy)
  have den:D y=Complex.normSq (U y):=by change Complex.normSq (chiAngle (U y) (Real.pi/2))=_;rw [kn_sZero_actual_angle_uses_U]
  have dn:D y≠0:=den ▸ (Complex.normSq_pos.mpr un).ne'
  have v:V= -(1-U y)/U y:=by
    change -(sinAngle (Real.pi/2))*(1-U y)/chiAngle (U y) (Real.pi/2)=_
    rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
  have scalar:f/D y=p^2+b^2+Complex.normSq (Φ y/U y)-1:=by
    change stationaryNorm (g y) stationTime/D y=(-V.re)^2+V.im^2+Complex.normSq (Φ y/U y)-1
    rw [P.fErnst y hy,den,v]
    exact kn_actual_the_original_two_complex_potentials_read_the_old_stationary_norm_divided_by_the_same_denominator (U y) (Φ y) un
  have time:(∑j:Ix4,stationTime j*w y j)=1-D y:=by simp [stationTime,w,actualRecoveryNativeGaugeFromOldMetric]
  have cmp:=congrFun (actual_rank_Killing_flat (g y) stationTime (w y) (D y) dn time) 0
  change stationaryFlat (G y) stationTime 0=stationaryFlat (g y) stationTime 0-f*(w y 0)/D y at cmp
  rw [actual_recovery_stationary_time_flat_reads_zero_row,actual_recovery_stationary_time_flat_reads_zero_row] at cmp
  have w0:w y 0=1-D y:=rfl
  have orig:g y 0 0= -f:=by rw [show f= -(g y 0 0) from actual_norm_stationTime_is_coordinate _,neg_neg]
  have gx:G y 0 0= -f/D y:=by rw [cmp,w0,orig];field_simp [dn];ring
  obtain ⟨conn,lor,sy,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart Ω g Er Φ F H P safe y hy pos
  have gram:=actual_recovery_forward_true_product_same_registered_metric_all_vectors G y conn lor sy pos (eAxis 0) (eAxis 0)
  change chartB G y (eAxis 0) (eAxis 0)= -(N^2)*(eAxis 0) 0*(eAxis 0) 0+
    endMatrixPair h (actualRecoveryTrueSpatialPart (eAxis 0)+(eAxis 0) 0 • X) (actualRecoveryTrueSpatialPart (eAxis 0)+(eAxis 0) 0 • X) at gram
  have tt:(eAxis 0) 0=(1:ℝ):=by simp [eAxis]
  have zero:actualRecoveryTrueSpatialPart (eAxis 0)=0:=rest_actual_graph_projection_axis0
  simp only [chartB_axes,zero,tt,one_smul,zero_add,mul_one] at gram
  rw [neg_div] at gx
  rw [gx] at gram
  have xs:endMatrixPair h X X=N^2-f/D y:=by linarith only [gram]
  exact ⟨xs,scalar,by linarith only [xs,scalar]⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_genuine_regular_Ernst_chart_identifies_the_length_of_the_original_shift_and_both_rotating_scalar_balances_without_an_external_norm_registration
