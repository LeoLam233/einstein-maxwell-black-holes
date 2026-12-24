import TOD2_FORWARD_KN_ACTUAL_THE_STRICT_LAPSE_OF_ONE_ORIGINAL_MAXIMAL_SECTION_PAYS_THE_PROJECTIVE_DENOMINATORS_ON_THE_WHOLE_TRUE_DOC_FOR_EVERY_LATER_HORIZONTAL_GRAPH_AND_NORMALIZATION_M86
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_POSITIVE_GRAPH_LAPSE_AND_NONNEGATIVE_REDUCED_GAP_SELECT_THE_SIGN_OF_THE_ORIGINAL_RADIAL_ERNST_SCALAR_EVERYWHERE_FROM_THE_ONE_ADM_END_WITHOUT_ASSUMING_IT_POSITIVE_M88
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

open KNConverse

theorem kn_actual_the_same_complex_reciprocal_ernst_and_the_two_rotated_potential_rows_pay_the_full_Bochner_mass_identity (u φ c:ℂ) (un:u≠0) (cu:Complex.normSq c=1):
    let p:= -(-(1-u)/u).re
    let a:=c*φ/u
    2*Complex.normSq u*(p+1-Complex.normSq a/2)=2*u.re-Complex.normSq φ:=by
  intro p a
  have ratio:-(1-u)/u=1-u⁻¹:=by field_simp [un];ring
  have add:p+1=(u⁻¹).re:=by
    change -(-(1-u)/u).re+1=_
    rw [ratio,Complex.sub_re,Complex.one_re];ring
  have prod:u⁻¹*u=1:=inv_mul_cancel₀ un
  have dot:(u⁻¹).re*Complex.normSq u=u.re:=calc
    _ = (u⁻¹*u).re*u.re+(u⁻¹*u).im*u.im:=by rw [Complex.normSq_apply,Complex.mul_re,Complex.mul_im];ring
    _ = _:=by rw [prod];simp
  have mag:Complex.normSq a*Complex.normSq u=Complex.normSq φ:=by
    change Complex.normSq (c*φ/u)*Complex.normSq u=_
    rw [←map_mul,div_mul_cancel₀ _ un,map_mul,cu,one_mul]
  rw [add]
  nlinarith only [dot,mag]

theorem kn_actual_the_first_original_lapse_bound_already_produces_the_strictly_positive_physical_Bochner_mass_at_every_event_and_the_true_reciprocal_weight_on_the_entire_DOC_for_any_single_duality_phase
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σ q).val) (unit:∀q,H.g (σ q).val (n q) (n q)= -1)
    (lapse:∀q, -(H.g (σ q).val (D.a⁻¹ • H.T (σ q).val) (n q))∈Ioo (0:ℝ) 1)
    (c:ℂ) (cu:Complex.normSq c=1) (x:M) (hx:x∈H.outside):
    let f:= -(D.a⁻¹^2*H.g x (H.T x) (H.T x))
    let Er:=knActualRawPhysicalMarkedErnst H D x
    let U:ℂ:=(1-Er)/2
    let C:=c*(Complex.mk (D.a⁻¹*D.electric x) (D.a⁻¹*D.magnetic x))/U
    let p:= -(knActualReducedErnstValueAt Er).re
    let m:=p+1-Complex.normSq C/2
    2*Complex.normSq U*m=1-f ∧ 0<m ∧ 1/(2*m)=Complex.normSq U/(1-f):=by
  intro f Er U C p m
  obtain ⟨gap,up,_⟩:=kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC H D σ sec n unit lapse x hx
  have nz:U≠0:=fun z=>by change 0<U.re at up;rw [z] at up;exact (lt_irrefl (0:ℝ)) up
  let φ:=Complex.mk (D.a⁻¹*D.electric x) (D.a⁻¹*D.magnetic x)
  have re:Er.re=f-Complex.normSq φ:=by
    have pr (r j:ℝ):((r:ℂ)+Complex.I*(j:ℂ)).re=r:=by simp [Complex.mul_re]
    change (_+Complex.I*_).re=_
    rw [pr];change f-(D.a⁻¹*D.electric x)^2-(D.a⁻¹*D.magnetic x)^2=f-(_* _+_*_);ring
  have twore (b:ℂ):((2:ℂ)*b).re=(2:ℝ)*b.re:=by norm_num [Complex.mul_re]
  have twice:2*U.re=1-Er.re:=by
    have eq:(2:ℂ)*U=1-Er:=by change 2*((1-Er)/2)=_;ring
    simpa only [twore,Complex.sub_re,Complex.one_re] using congrArg Complex.re eq
  have reg:knActualReducedErnstValueAt Er= -(1-U)/U:=by
    change -(sinAngle (Real.pi/2))*(1-U)/chiAngle U (Real.pi/2)=_
    rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
  have id:2*Complex.normSq U*m=1-f:=by
    have a:=kn_actual_the_same_complex_reciprocal_ernst_and_the_two_rotated_potential_rows_pay_the_full_Bochner_mass_identity U φ c nz cu
    change 2*Complex.normSq U*(-(knActualReducedErnstValueAt Er).re+1-Complex.normSq C/2)=1-f
    rw [reg];change 2*Complex.normSq U*(-(-(1-U)/U).re+1-Complex.normSq (c*φ/U)/2)=1-f
    rw [a,twice,re];ring
  have den:0<2*Complex.normSq U:=mul_pos (by norm_num) (Complex.normSq_pos.mpr nz)
  have pos:0<m:=pos_of_mul_pos_right (id.symm ▸ gap) den.le
  refine ⟨id,pos,?_⟩
  apply (div_eq_div_iff (mul_ne_zero (by norm_num) pos.ne') gap.ne').mpr
  rw [one_mul,←id];ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_first_original_lapse_bound_already_produces_the_strictly_positive_physical_Bochner_mass_at_every_event_and_the_true_reciprocal_weight_on_the_entire_DOC_for_any_single_duality_phase
