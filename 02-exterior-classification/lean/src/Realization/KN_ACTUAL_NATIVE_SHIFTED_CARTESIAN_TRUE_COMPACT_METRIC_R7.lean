import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SHIFTED_CARTESIAN_FIVE_SLOTS_R5
import TOD2_REALIZATION_KN_ACTUAL_COMPACT_PROFILE_HAS_TRUE_FAR_ROOM_R4

/-! The compactified coefficients now read the original spacetime
metric on every real Cartesian tangent at the very same point. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1920000
local notation "E" => SpaceTimeModel

def knActualCompactBilinear
    (P:Parameters) (q:ℝ) (n:Spatial) (t w:ℝ) (u v:Spatial) : ℝ :=
  let s:=knActualShiftedCompactSigma P q n
  let d:=knActualShiftedCompactDelta P q
  let A:=knActualShiftedCompactPotential P q/s
  let i:=knActualAxialCartesianRow n u
  let j:=knActualAxialCartesianRow n v
  (-1+q*A)*t*w-P.spin*q^2*A*(t*j+w*i)+s*spatialDot u v+
    (s/d-s)*spatialDot n u*spatialDot n v+
    P.spin^2*q^2*(1+q*A)*i*j

theorem kn_actual_same_native_metric_pulls_exactly_to_shifted_compact_metric (P:Parameters) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
    let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let f:=(knActualCartesianWrite P).symm
    ∀(z:knActualShiftedFourCartesianOpen P) (u v:E),
      let x:=knActualCartesianSpatialCL z.val
      let q:=‖x‖⁻¹
      let n:=WithLp.ofLp (originalActualEuclideanDirection x)
      knActualNativeBLMetric P (f z) (mfderiv STModel STModel f z u) (mfderiv STModel STModel f z v)=
        knActualCompactBilinear P q n (axisRead 0 u) (axisRead 0 v)
          (WithLp.ofLp (knActualCartesianSpatialCL u)) (WithLp.ofLp (knActualCartesianSpatialCL v)) := by
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
  let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let f:=(knActualCartesianWrite P).symm
  change ∀(z:knActualShiftedFourCartesianOpen P) (u v:E),_
  intro z u v x q n
  let a:=WithLp.ofLp (knActualCartesianSpatialCL u)
  let b:=WithLp.ofLp (knActualCartesianSpatialCL v)
  let t:=axisRead 0 u
  let w:=axisRead 0 v
  let r:=(f z).2.1.val
  have r₀ : outer P<r:=(f z).2.1.property
  have rp:0<r:=(P.mass_pos.le.trans (kn_original_root_exact_and_nonnegative P (outer P)).2.2).trans_lt r₀
  have x₀:0<‖x‖:=((sub_nonneg.mpr (kn_original_root_exact_and_nonnegative P (outer P)).2.2).trans_lt z.property)
  have q₀ : q≠0:=(inv_pos.mpr x₀).ne'
  have rn:r=P.M+q⁻¹:=by
    have H: r=‖x‖+P.M:=(kn_actual_Cartesian_write_reads_time_radius_sphere P z).2.1
    rw [H,show q⁻¹=‖x‖ from inv_inv ‖x‖,add_comm]
  have Ns:(f z).2.2.val=n:=(kn_actual_Cartesian_write_reads_time_radius_sphere P z).2.2
  have N : spatialDot n n=1:=Ns ▸ (f z).2.2.property
  let s:=wholeSphereSigma (radialA P r) P.spin n
  let d:=radialDelta P r
  let A:=2*P.M*r-P.charge^2
  have Se : s=sigma P r (actualAxisSquare n):=by
    have V : actualAxisSquare n=1-(n 2)^2:=by
      have N₀:n 0^2+n 1^2+n 2^2=1:=by
        simpa only [spatialDot,Fin.sum_univ_three,pow_two] using N
      change n 0^2+n 1^2=_
      linarith only [N₀]
    rw [V]
    rfl
  have s₀:s≠0:=by
    have M : s=r^2+P.spin^2*(n 2)^2:=by unfold s wholeSphereSigma radialA;ring
    rw [M]
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos rp) (by positivity)).ne'
  have Ju := kn_actual_same_Cartesian_inverse_five_true_BL_tangent_slots P z u
  have Jv := kn_actual_same_Cartesian_inverse_five_true_BL_tangent_slots P z v
  let U:=mfderiv STModel STModel f z u
  let V:=mfderiv STModel STModel f z v
  change knActualWholeSphereExteriorBilinear (radialA P r) P.spin d (f z).2.2.val
    (knActualNativeBLVelocity P (f z) U) (knActualNativeBLVelocity P (f z) V)=_
  rw [Ju,Jv,Ns]
  have J := original_same_BL_metric_has_full_shifted_Cartesian_components P r q t w n a b N s₀
  refine J.trans ?_
  have c₀ : q^2*s=knActualShiftedCompactSigma P q n∧
      q^2*d=knActualShiftedCompactDelta P q∧q^2*A=q*knActualShiftedCompactPotential P q:=by
    have H:=kn_actual_shifted_compact_reconstructs_same_BL_scalars P q n q₀ N
    simpa only [←rn,d,A,Se] using H
  obtain ⟨S,D,Ae⟩:=c₀
  have T:A/s=q*(knActualShiftedCompactPotential P q/knActualShiftedCompactSigma P q n):=by
    rw [←S,←mul_div_assoc,←Ae]
    exact (mul_div_mul_left A s (pow_ne_zero 2 q₀)).symm
  have Dd:s/d=knActualShiftedCompactSigma P q n/knActualShiftedCompactDelta P q:=by
    rw [←S,←D]
    exact (mul_div_mul_left s d (pow_ne_zero 2 q₀)).symm
  change (-1+A/s)*t*w-P.spin*q*(A/s)*(t*knActualAxialCartesianRow n b+w*knActualAxialCartesianRow n a)+
    s*q^2*spatialDot a b+(s/d-s*q^2)*spatialDot n a*spatialDot n b+
    P.spin^2*q^2*(1+A/s)*knActualAxialCartesianRow n a*knActualAxialCartesianRow n b=_
  rw [T,Dd,mul_comm s (q^2),S]
  unfold knActualCompactBilinear
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_native_metric_pulls_exactly_to_shifted_compact_metric
