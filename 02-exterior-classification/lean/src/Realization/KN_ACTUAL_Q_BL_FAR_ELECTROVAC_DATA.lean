import TOD2_REALIZATION_KN_ACTUAL_Q_NATIVE_PHYSICAL_TWO_TANGENT_FIELDS_R2
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_FARADAY_R2

/-! The exact original BL written metric and real charge pencil
in the regular q chart at every exterior radius. This does not
extrapolate a root-neighborhood thickness to the far exterior. -/
namespace EMClassification.KNConverse
open Set Function Matrix EMClassification.Tod3.StationaryTransform
open scoped BigOperators ContDiff Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
local notation "E" => SpaceTimeModel

theorem kn_actual_BL_q_written_metric_equals_signed_zero_plus_true_radial_term
    (P:Parameters) (x:E) (i j:Ix4) :
    actualKNWrittenMetric P x i j=knOriginalSignedQMetric P 0 x i j+
      (sigma P (axisRead 1 x) (1-(axisRead 2 x)^2)/radialDelta P (axisRead 1 x))*
        axisRead 1 (eAxis i)*axisRead 1 (eAxis j) := by
  unfold actualKNWrittenMetric knSamePhysicalMetric knOriginalSignedQMetric actualKNWrittenS
  unfold knOrientedPhaseCoframe knOriginalSignedQFrame knOriginalSignedQFrameMetric
  fin_cases i <;> fin_cases j <;>
    norm_num [axisRead,eAxis,Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply,Fin.sum_univ_four] <;>
    ring

theorem kn_native_Q_explicit_both_charge_fields_match_BL_physical_tangent_axes
    (P:Parameters) (Qe Qm:ℝ) (x:E) (Q:axisRead 2 x∈Ioo (-1:ℝ) 1) (r0:0<axisRead 1 x)
    (i j:Ix4) :
    let r:=axisRead 1 x
    let q:=axisRead 2 x
    let φ:=axisRead 3 x
    let K:=fun (w:E)=>((axisRead 0 w,axisRead 1 w),
      knActualPositiveLatVelocity q φ (axisRead 2 w) (axisRead 3 w))
    knNativeDyonicPencil P.spin r Qe Qm (knActualPositiveLatSphere q φ) (K (eAxis i)) (K (eAxis j))=
      knActualExplicitQFaraday P.spin Qe Qm x i j := by
  intro r q φ K
  let J:=fun (k l:Ix4)=>axisRead k (eAxis l)
  have D (k l:Ix4) : J k l=knActualQOne k l := by simp [J,axisRead,eAxis,knActualQOne,eq_comm]
  have ⟨A,B⟩:=kn_native_Q_both_charge_pencils_read_exact_from_sphere_tangent P.spin r q φ
    (J 0 i) (J 1 i) (J 2 i) (J 3 i) (J 0 j) (J 1 j) (J 2 j) (J 3 j) Q r0
  unfold knNativeDyonicPencil
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  change Qe*knNativeElectricPencil P.spin r _ _ _+Qm*knNativeMagneticPencil P.spin r _ _ _=_
  rw [A,B]
  simp [D,knActualExplicitQFaraday,knActualQWedge,knActualQEta,knActualQXi,r,q]

theorem kn_native_Q_original_BL_metric_matches_true_exterior_written_rows
    (P:Parameters) (x:E) (r0:0<axisRead 1 x) (Q:axisRead 2 x∈Ioo (-1:ℝ) 1) (i j:Ix4) :
    let r:=axisRead 1 x
    let q:=axisRead 2 x
    let φ:=axisRead 3 x
    let V:=fun (w:E)=>((axisRead 0 w,axisRead 1 w),
      knActualPositiveLatVelocity q φ (axisRead 2 w) (axisRead 3 w))
    knActualWholeSphereExteriorBilinear (radialA P r) P.spin (radialDelta P r)
      (knActualPositiveLatSphere q φ) (V (eAxis i)) (V (eAxis j))=actualKNWrittenMetric P x i j := by
  intro r q φ V
  let n:=knActualPositiveLatSphere q φ
  let A:=radialA P r
  let Δ:=radialDelta P r
  have G := kn_native_Q_whole_signed_metric_matches_true_signed_written_rows P 0 x r0 Q i j
  have T₁ := (kn_actual_bundled_whole_sphere_metrics_read_exactly A P.spin Δ 0 n (V (eAxis i)) (V (eAxis j))).1
  have T₀ := (kn_actual_bundled_whole_sphere_metrics_read_exactly A P.spin Δ 0 n (V (eAxis i)) (V (eAxis j))).2
  have NS:wholeSphereSigma A P.spin n=sigma P r (1-q^2) := by
    unfold wholeSphereSigma
    change A-P.spin^2*(1-(-q)^2)=_
    rw [neg_sq]
    rfl
  rw [kn_actual_BL_q_written_metric_equals_signed_zero_plus_true_radial_term,←G,T₁,T₀]
  unfold wholeSphereKNExteriorMetric wholeSphereKNSignedCollarMetric
  dsimp only
  rw [NS]
  ring

theorem kn_actual_same_written_BL_q_explicit_dyonic_electrovac_all_exterior_radii
    (P:Parameters) (Qe Qm:ℝ) (C:P.charge=physicalTotalKNCharge Qe Qm) (x:E)
    (X:x∈actualKNPositiveOrientationBox (outer P)) :
    EinsteinMaxwellAt (actualKNWrittenMetric P) (knActualExplicitQFaraday P.spin Qe Qm) x := by
  let O:=actualKNPositiveOrientationBox (outer P)
  have Op: IsOpen O:=(kn_off_axis_actual_box_open_and_convex (outer P)).1
  have Eq : EqOn (knDyonicOriginalWrittenFaraday P Qe Qm) (knActualExplicitQFaraday P.spin Qe Qm) O :=
    fun y Y=>kn_actual_Q_explicit_dyonic_agrees_with_same_BL_physical_pencil P Qe Qm C y
      (kn_offshell_actual_written_exterior_positivity P y Y).1
  apply (converse_actual_electrovac_rewrites_same_open_overlap _ _ _ _ O Op (fun _ _=>rfl) Eq x X).1
  exact kn_original_same_metric_dyonic_electrovac_of_pure_model P Qe Qm x X
    (kn_original_actual_electrovac_for_every_physical_mass P x X)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_BL_q_written_metric_equals_signed_zero_plus_true_radial_term
#print axioms EMClassification.KNConverse.kn_native_Q_explicit_both_charge_fields_match_BL_physical_tangent_axes
#print axioms EMClassification.KNConverse.kn_native_Q_original_BL_metric_matches_true_exterior_written_rows
#print axioms EMClassification.KNConverse.kn_actual_same_written_BL_q_explicit_dyonic_electrovac_all_exterior_radii
