import TOD2_FORWARD_KN_ACTUAL_FULL_KN_PENCIL_UNDER_ANY_DIAGONAL_SIGNS_HAS_EXACT_AXIAL_AND_MAGNETIC_PARITIES_M22
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_WRITTEN_METRIC_PHYSICAL_PULL_R3
import TOD2_REALIZATION_KN_ACTUAL_SHIFTED_CARTESIAN_DELTA_AND_DET_R2
import TOD2_FORWARD_MP_ACTUAL_FOUR_ORTHOGONAL_ACTION_MOVES_ALL_CENTERS_AND_KEEPS_TIME_M1
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_FARADAY_FROM_SAME_FIVE_SLOTS_R3

/-! Spatial inversion fixes the Kerr spin pseudovector and the
stationary generator, while magnetic charge is a pseudoscalar. This
is one definite change of chart, independent of the end frame found
from the original solution; no axial-alignment assumption. -/
namespace EMClassification.KNConverse
open Set Filter Function Metric ConverseGlue MPCenters
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
local notation "E" => SpaceTimeModel
local notation "L" => actualSphereHomotopySpatialInclusion
local notation "π₃" => actualSingleCoulombSpatialProjection

def knActualNativeFullSpatialParity:E→L[ℝ]E:=(axisRead 0).smulRight (eAxis 0)-(L).comp π₃

theorem kn_actual_full_native_spatial_parity_preserves_time_and_negates_all_three_actual_components (z:E) :
    let I:=knActualNativeFullSpatialParity
    axisRead 0 (I z)=axisRead 0 z ∧ knActualCartesianSpatialCL (I z)= -knActualCartesianSpatialCL z ∧ I (I z)=z := by
  intro I
  have clk (y:E):axisRead 0 (I y)=axisRead 0 y:=by change y 0*(1:ℝ)-0=y 0;ring
  have sp (y:E):π₃ (I y)= -π₃ y:=by
    change π₃ (y 0 • eAxis 0-L (π₃ y))=_
    rw [map_sub,map_smul,(mp_actual_one_pole_spatial_projection_slots 0).1,smul_zero,
      mp_actual_angular_spatial_coordinate_projection_is_original,zero_sub]
  have read (y:E):knActualCartesianSpatialCL y=π₃ y:=(kn_actual_shifted_Cartesian_spatial_projection_is_published y).trans (by ext i;rfl)
  refine ⟨clk z,by rw [read,sp,read],?_⟩
  change (axisRead 0 (I z)) • eAxis 0-L (π₃ (I z))=z
  rw [clk,sp,map_neg,sub_neg_eq_add]
  ext i
  fin_cases i
  · change z 0*(1:ℝ)+0=z 0;ring
  · change z 0*(0:ℝ)+z 1=z 1;ring
  · change z 0*(0:ℝ)+z 2=z 2;ring
  · change z 0*(0:ℝ)+z 3=z 3;ring

theorem kn_actual_true_spatial_parity_maps_its_whole_original_radial_exterior_to_itself
    (P:Parameters) (z:E) : knActualNativeFullSpatialParity z∈knActualShiftedFourCartesianOpen P ↔ z∈knActualShiftedFourCartesianOpen P := by
  change outer P-P.M<‖knActualCartesianSpatialCL (knActualNativeFullSpatialParity z)‖ ↔ _
  rw [(kn_actual_full_native_spatial_parity_preserves_time_and_negates_all_three_actual_components z).2.1,norm_neg]
  rfl

theorem kn_actual_reflecting_all_spatial_rows_preserves_the_exterior_metric_and_flips_exactly_its_magnetic_coefficient
    (P:Parameters) (qe qm:ℝ) (z:knActualShiftedFourCartesianOpen P) (u v:E):
    let I:=knActualNativeFullSpatialParity
    chartB (knActualCompactWrittenMetric P) (I z.val) (I u) (I v)=chartB (knActualCompactWrittenMetric P) z.val u v ∧
      chartB (knActualCartesianWrittenFaraday P qe qm) (I z.val) (I u) (I v)=
        chartB (knActualCartesianWrittenFaraday P qe (-qm)) z.val u v := by
  intro I
  let z':knActualShiftedFourCartesianOpen P:=⟨I z.val,(kn_actual_true_spatial_parity_maps_its_whole_original_radial_exterior_to_itself P z.val).2 z.property⟩
  let x:=knActualCartesianSpatialCL
  let d:=fun y:E=>WithLp.ofLp (originalActualEuclideanDirection (x y))
  let q:=‖x z.val‖⁻¹
  have clk (y:E):axisRead 0 (I y)=axisRead 0 y:=(kn_actual_full_native_spatial_parity_preserves_time_and_negates_all_three_actual_components y).1
  have sp (y:E):x (I y)= -x y:=(kn_actual_full_native_spatial_parity_preserves_time_and_negates_all_three_actual_components y).2.1
  have dr:d z'.val= -d z.val:=by
    change WithLp.ofLp (‖x (I z.val)‖⁻¹ • x (I z.val))=_
    rw [sp,norm_neg,smul_neg]
    rfl
  have nr:‖x z'.val‖=‖x z.val‖:=by rw [show x z'.val= -x z.val from sp z.val,norm_neg]
  have s₁ (y:E):WithLp.ofLp (x (I y))= -(WithLp.ofLp (x y)):=by rw [sp];rfl
  have dc (k:knActualShiftedFourCartesianOpen P) (a b:E):
      chartB (knActualCompactWrittenMetric P) k.val a b=
        knActualCompactBilinear P (‖x k.val‖⁻¹) (d k.val) (axisRead 0 a) (axisRead 0 b) (WithLp.ofLp (x a)) (WithLp.ofLp (x b)):=
    (kn_actual_compact_cartesian_written_metric_reads_native_pull P k (kn_actual_compact_radial_delta_positive_in_entire_Cartesian_exterior P k).ne' a b).symm.trans
      (kn_actual_same_native_metric_pulls_exactly_to_shifted_compact_metric P k a b)
  have fc (e m:ℝ) (k:knActualShiftedFourCartesianOpen P) (a b:E):
      chartB (knActualCartesianWrittenFaraday P e m) k.val a b=knActualCartesianFaradayNativeRows P e m k.val a b:=
    (kn_actual_same_Cartesian_inverse_pulls_actual_Faraday_bilinear P e m k a b).symm.trans (kn_actual_same_Cartesian_inverse_pulls_the_actual_Faraday_native_rows P e m k a b)
  have dt (n w:Spatial):spatialDot (-n) (-w)=spatialDot n w:=by simp [spatialDot]
  have ax (n w:Spatial):knActualAxialCartesianRow (-n) (-w)=knActualAxialCartesianRow n w:=by simp [knActualAxialCartesianRow]
  have sg (n:Spatial):knActualShiftedCompactSigma P q (-n)=knActualShiftedCompactSigma P q n:=by simp [knActualShiftedCompactSigma]
  let vel:=knActualSignedBLVelocity (-1) (-1) (-1)
  have negs (n:Spatial):knActualSignedSpatialVector (-1) (-1) (-1) n= -n:=by
    funext i
    fin_cases i <;> simp [knActualSignedSpatialVector]
  have sl (w:E):knActualShiftedCartesianBLSlots q (-d z.val) (axisRead 0 w) (-(WithLp.ofLp (x w)))=
      vel (knActualShiftedCartesianBLSlots q (d z.val) (axisRead 0 w) (WithLp.ofLp (x w))):=by
    unfold vel knActualSignedBLVelocity knActualShiftedCartesianBLSlots
    dsimp only
    rw [dt,negs]
    congr 1
    funext i
    simp
    ring
  constructor
  · change chartB _ z'.val _ _=_
    rw [dc z' (I u) (I v),dc z u v,nr,dr,clk,clk,s₁,s₁]
    change knActualCompactBilinear P q _ _ _ _ _=knActualCompactBilinear P q _ _ _ _ _
    simp only [knActualCompactBilinear,sg,dt,ax]
  · change chartB _ z'.val _ _=_
    rw [fc qe qm z',fc qe (-qm) z]
    change knNativeDyonicPencil P.spin (‖x z'.val‖+P.M) qe qm (d z'.val) _ _=
      knNativeDyonicPencil P.spin (‖x z.val‖+P.M) qe (-qm) (d z.val) _ _
    change knNativeDyonicPencil P.spin (‖x z'.val‖+P.M) qe qm (d z'.val)
      (knActualShiftedCartesianBLSlots (‖x z'.val‖⁻¹) (d z'.val) (axisRead 0 (I u)) (WithLp.ofLp (x (I u))))
      (knActualShiftedCartesianBLSlots (‖x z'.val‖⁻¹) (d z'.val) (axisRead 0 (I v)) (WithLp.ofLp (x (I v))))=_
    rw [nr,dr,clk,clk,s₁,s₁,sl,sl,←negs (d z.val)]
    simpa only [neg_mul_neg,one_mul,neg_one_mul] using
      kn_actual_signed_axis_frame_preserves_full_electric_weight_and_reverses_magnetic_volume_by_its_actual_sign (-1) (-1) (-1)
        (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) P.spin (‖x z.val‖+P.M) qe qm (d z.val) _ _

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_full_native_spatial_parity_preserves_time_and_negates_all_three_actual_components
#print axioms EMClassification.KNConverse.kn_actual_reflecting_all_spatial_rows_preserves_the_exterior_metric_and_flips_exactly_its_magnetic_coefficient
