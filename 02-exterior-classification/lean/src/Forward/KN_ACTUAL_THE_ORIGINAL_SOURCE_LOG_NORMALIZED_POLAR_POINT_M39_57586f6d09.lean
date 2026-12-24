import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_INVERSE_ROUND_CHART_DEVELOPS_TO_ITS_EXACT_SIGNED_CONE_POINT_ON_THE_WHOLE_OPEN_POLAR_ROOM_AND_NEVER_USES_ITS_DEFAULT_ORBIT_M39

/-! Each back-chart point has the source's own p and N, without an extra
radial registration. The cone radius fixes their sum; the same nonnegative
d fixes their difference, including the entire extremal branch. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry KNConverse ConverseGlue RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_positive_electric_and_lapse_roots_are_recovered_from_their_one_original_cone_radius_at_the_polar_address
    (d R p N:ℝ) (d0:0≤d) (gt:d<R) (pp:0<p) (np:0<N)
    (gap:p^2-N^2=d^2)
    (radius:actualRoundLapseRadius d p N=knActualUnitRoundConeRadius d (1+R)):
    p=R ∧ N=knActualUnitRoundLapse d (1+R) := by
  let L:=knActualUnitRoundLapse d (1+R)
  have rn:0<R:=d0.trans_lt gt
  have rs:0<R^2-d^2:=by nlinarith only [mul_pos (sub_pos.mpr gt) (add_pos_of_pos_of_nonneg rn d0)]
  have li:L^2=R^2-d^2:=by
    change (Real.sqrt (((1+R)-1)^2-d^2))^2=_
    rw [show (1+R)-1=R by ring,Real.sq_sqrt rs.le]
  have eq:p+N=R+L:=by
    change (p+N)/actualRoundLapseScale d=((1+R)-1+L)/actualRoundLapseScale d at radius
    rw [show (1+R)-1=R by ring] at radius
    exact (div_left_inj' (actual_round_lapse_scale_positive d).ne').mp radius
  have prod:(p-N)*(p+N)=(R-L)*(p+N):=by
    conv_rhs=>rw [eq]
    nlinarith only [gap,li]
  have sub:p-N=R-L:=mul_right_cancel₀ (add_pos pp np).ne' prod
  exact ⟨by linarith only [eq,sub],by change N=L;linarith only [eq,sub]⟩

theorem kn_actual_every_original_inverse_polar_orbit_gives_its_true_p_and_N_in_the_real_source_fields
    {B:Type*} [TopologicalSpace B] (P:KNConverse.Parameters) (m d:ℝ)
    (mp:0<m) (d0:0≤d) (pm:P.M=m) (o:B) (c:SpaceModel) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel)
    (Q:B≃ₜactualRecoveryRadialExterior c (actualRoundInnerRadius d)) (p N:B→ℝ)
    (source:∀q,0<p q ∧ 0<N q ∧ (p q)^2-(N q)^2=d^2 ∧
      dist (Q q).val c=actualRoundLapseRadius d (p q) (N q))
    (y:E) (rd:d<axisRead 1 y-1) (angle:axisRead 2 y∈Ioo 0 Real.pi):
    let r:=axisRead 1 y
    let z:=knActualUnitPolarToNativeQ m y
    let x:=restActualGraphProjection (knActualQToShiftedCartesian P z)
    let v:=knActualPhysicalCartesianToDevelopedLabels m (actualRoundLapseScale d) d c A x
    let q:=knActualGlobalRoundOrbitInverse o c (actualRoundInnerRadius d) Q v
    p q=r-1 ∧ N q=knActualUnitRoundLapse d r := by
  intro r z x v q
  obtain ⟨_,_,adr⟩:=kn_actual_forward_normalized_polar_back_chart_returns_the_true_radial_developed_point_and_not_its_off_region_default
    P m d mp d0 pm o c A Q y rd angle
  let n:=WithLp.toLp 2 (actualRoundAngularPoint (axisRead 2 y) (axisRead 3 y))
  let ρ:=knActualUnitRoundConeRadius d r
  have he:dist (Q q).val c=ρ:=by
    change (Q q).val=c+A.symm (ρ • n) at adr
    have norm:‖n‖=1:=by
      have z:(‖n‖:ℝ)^2=1:=(real_inner_self_eq_norm_sq n).symm.trans
        ((kn_actual_euclidean_real_inner_reads_the_original_oriented_three_component_dot n n).trans
          (actual_round_angular_metric_all_slots (axisRead 2 y) (axisRead 3 y)).1)
      nlinarith only [z,norm_nonneg n]
    have rp:0≤ρ:=by apply div_nonneg _ (actual_round_lapse_scale_positive d).le; exact add_nonneg (d0.trans_lt rd).le (Real.sqrt_nonneg _)
    rw [adr,dist_eq_norm,add_sub_cancel_left,A.symm.norm_map,norm_smul,Real.norm_of_nonneg rp,norm,mul_one]
  obtain ⟨pp,np,gap,rad⟩:=source q
  have id:1+(r-1)=r:=by ring
  have roots:=kn_actual_the_positive_electric_and_lapse_roots_are_recovered_from_their_one_original_cone_radius_at_the_polar_address
    d (r-1) (p q) (N q) d0 rd pp np gap (by rw [id];exact rad.symm.trans he)
  rwa [id] at roots

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_original_inverse_polar_orbit_gives_its_true_p_and_N_in_the_real_source_fields
