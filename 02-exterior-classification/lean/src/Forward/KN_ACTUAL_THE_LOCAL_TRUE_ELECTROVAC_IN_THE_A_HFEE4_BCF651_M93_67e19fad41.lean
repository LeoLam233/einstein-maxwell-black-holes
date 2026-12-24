import integration_tod3.StationaryActualBasicGaugeComposition
import TOD2_FORWARD_KN_ACTUAL_ONE_CLOSED_BASIC_CONSTANT_CORRECTION_PRODUCES_A_GENUINE_ELECTROVAC_LOCAL_PRIMITIVE_EQUAL_TO_THE_PRESCRIBED_HORIZONTAL_C_HA66E4AC490_M92
import TOD2_FORWARD_KN_ACTUAL_ONE_INTRINSIC_RANK_PULL_OF_THE_ORIGINAL_METRIC_AND_THE_SAME_SECTION_CLOCK_READS_THE_WHOLE_TRANSFORMED_METRIC_IN_FOUR_REAL_DIRECTIONAL_COLUMNS_M82
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 StationaryRicci StationaryTransform ChartCovariance RestHarmonic
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

def knActualShiftedHorizontalBasis (b:E→V4) (i:Ix4) (x:E):E:=eAxis i+(b x i) • eAxis 0

theorem kn_actual_one_pointwise_vertical_shear_frame_reads_the_whole_affine_tensor_congruence_in_its_four_actual_basis_vectors_for_an_arbitrary_bilinear_two_tensor
    (G:Cov2) (b:E→V4) (x:E) (i j:Ix4):
    let v:=b x
    let C:=1+rankTerm stationTime v
    chartB G x (knActualShiftedHorizontalBasis b i x) (knActualShiftedHorizontalBasis b j x)=(C.transpose*G x*C) i j:=by
  intro v C
  have dc:actualRankA stationTime v 1=C:=by simp [actualRankA,C]
  have z:=kn_actual_the_native_stationary_rank_metric_expands_in_its_own_four_real_mixed_rows (G x) v 1 i j
  change 1*(((actualRankA stationTime v 1).transpose*G x*actualRankA stationTime v 1) i j)=_ at z
  rw [dc,one_mul] at z
  rw [z]
  unfold knActualShiftedHorizontalBasis
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,chartB_axes,one_mul,div_one]
  change G x i j+v i*G x 0 j+v j*(G x i 0+v i*G x 0 0)=_
  ring

theorem kn_actual_every_point_matched_canonical_horizontal_gauge_is_the_full_metric_read_of_a_genuine_electrovac_local_solution_on_its_own_smooth_moving_vertical_frame_in_a_true_open_germ
    (Ω:Set E) (g:Cov2) (Er:E→ℂ) (K:E→Two) (P:ActualErnstPrimitiveBox Ω g Er K)
    (x:E) (hx:x∈Ω) (un:originalU Er x≠0):
    let U:=originalU Er
    let t:=Real.pi/2
    let D:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _=>w) t
    ∃V:CanonicalRotationPrimitive Ω U K,
      let r:=V.angle t
      let b:=fun z=>w z-r z
      let f:=knActualShiftedHorizontalBasis b
      r x=w x ∧ (∀i,f i x=eAxis i) ∧ (∀z∈Ω,f 0 z=eAxis 0) ∧
      (∀i j,(fun z=>chartB (registeredAngleMetric g U V.angle t) z (f i z) (f j z))=ᶠ[𝓝 x](fun z=>G z i j)) ∧
      (∀z∈Ω,dOne (dChartOne (fun a=>realToComplexSlot (r a)) z)=registeredPrimitiveTheta U K 0 z):=by
  intro U t D w G
  obtain ⟨V,c,curl⟩:=kn_actual_the_horizontal_covector_of_the_given_raw_metric_and_normalized_clock_at_any_event_is_the_value_of_a_true_smooth_EM_primitive_with_all_real_spatial_curl_rows Ω g Er K P x hx
  let r:=V.angle t
  let b:=fun z=>w z-r z
  let f:=knActualShiftedHorizontalBasis b
  have eq:r x=w x:=c
  have nr(z:E) (hz:z∈Ω):r z 0=1-D z:=(actual_canonical_primitive_reads Ω U K P.isOpen V z hz).1 t
  have us:DifferentiableAt ℝ U x:=(((actual_originalU_smooth_on Ω Er P.ernstSmooth) x hx).contDiffAt (P.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have good:∀ᶠ z in 𝓝 x,z∈Ω ∧ U z≠0:=by
    have area:∀ᶠ z in 𝓝 x,z∈Ω:=P.isOpen.mem_nhds hx
    exact area.and (us.continuousAt.eventually (isOpen_compl_singleton.mem_nhds un))
  refine ⟨V,eq,?_,?_,?_,curl⟩
  · intro i
    change eAxis i+(w x i-r x i) • eAxis 0=eAxis i
    rw [eq,sub_self,zero_smul,add_zero]
  · intro z hz
    change eAxis 0+(1-D z-r z 0) • eAxis 0=eAxis 0
    rw [nr z hz,sub_self,zero_smul,add_zero]
  · intro i j
    filter_upwards [good] with z hz
    have dd:D z≠0:=by change Complex.normSq (chiAngle (U z) t)≠0;rw [KNConverse.kn_sZero_actual_angle_uses_U];exact (Complex.normSq_pos.mpr hz.2).ne'
    have st:(∑i,stationTime i*r z i)=1-D z:=by simpa [stationTime,ite_mul] using nr z hz.1
    have tr:=actual_added_primitive_metric_is_gauge (g z) stationTime (r z) (b z) (D z) dd st
    have add:r z+b z=w z:=by change r z+(w z-r z)=w z;abel
    rw [add] at tr
    have h:=kn_actual_one_pointwise_vertical_shear_frame_reads_the_whole_affine_tensor_congruence_in_its_four_actual_basis_vectors_for_an_arbitrary_bilinear_two_tensor (registeredAngleMetric g U V.angle t) b z i j
    exact h.trans (congrArg (fun Y:FourMatrix=>Y i j) tr.symm)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_point_matched_canonical_horizontal_gauge_is_the_full_metric_read_of_a_genuine_electrovac_local_solution_on_its_own_smooth_moving_vertical_frame_in_a_true_open_germ
