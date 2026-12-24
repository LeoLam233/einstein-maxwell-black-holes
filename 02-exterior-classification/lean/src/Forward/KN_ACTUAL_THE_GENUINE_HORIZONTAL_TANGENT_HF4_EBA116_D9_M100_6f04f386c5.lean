import TOD2_FORWARD_KN_ACTUAL_THE_TWO_SAME_ORIGINAL_MAXWELL_TWO_FORMS_ON_THE_TRUE_HORIZONTAL_SECTION_NEED_NO_EXTENSION_OF_THE_STATIONARY_PRODUCT_CLOC_H1A9101F6E3_M98
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 SpinClifford StationaryRotation StationaryTransform
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_original_clock_free_finite_face_rank_simultaneously_gives_the_true_shift_covector_and_all_spatial_metric_entries_on_every_tangent_to_the_same_section_without_any_extension_of_its_four_dimensional_stationary_clock
    (G:ChartBilinear) (T:E) (dt:E→L[ℝ]ℝ) (d:ℝ) (dz:d≠0) (qz:1+G T T≠0)
    (clock:dt T=1) (v w:E) (vh:dt v=0) (wh:dt w=0) (sy:G v T=G T v):
    let R:=knActualOriginalSectionRankCLM T (knActualOriginalSectionPrimitiveCLM G T dt d) d
    let B:=knActualOriginalSectionTransformedMetricCLM G T dt d
    R T=d⁻¹ • T ∧ B T v=G T v/(1+G T T) ∧
      B v w=d*(G v w-((2+G T T)/(1+G T T)^2)*G T v*G T w):=by
  intro R B
  let t:=G T T
  let q:=1+t
  have time:R T=d⁻¹ • T:=by
    change T+(d⁻¹*(-(d/q)*t+(1-d/q)*dt T)) • T=d⁻¹ • T
    rw [clock,mul_one]
    have eq:1+d⁻¹*(-(d/q)*t+(1-d/q))=d⁻¹:=by dsimp [q,t];field_simp [dz,qz];ring
    calc
      _=(1+d⁻¹*(-(d/q)*t+(1-d/q))) • T:=by rw [add_smul,one_smul]
      _= _:=by rw [eq]
  have vt:R v=v+(-q⁻¹*G T v) • T:=
    kn_actual_on_every_real_section_direction_the_original_unintegrated_rank_gives_the_same_intrinsic_clock_free_face_vector_independently_of_the_stationary_exterior_clock_jet_and_of_the_projective_denominator G T dt d dz v vh
  have wt:R w=w+(-q⁻¹*G T w) • T:=
    kn_actual_on_every_real_section_direction_the_original_unintegrated_rank_gives_the_same_intrinsic_clock_free_face_vector_independently_of_the_stationary_exterior_clock_jet_and_of_the_projective_denominator G T dt d dz w wh
  refine ⟨time,?_,?_⟩
  · change d*G (R T) (R v)=G T v/q
    rw [time,vt]
    simp only [map_smul,map_add,_root_.smul_apply,smul_eq_mul]
    dsimp [q,t];field_simp [dz,qz];ring
  · change d*G (R v) (R w)=d*(G v w-(2+t)/q^2*G T v*G T w)
    rw [vt,wt]
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,sy]
    dsimp [q,t]
    field_simp [qz];ring
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_clock_free_finite_face_rank_simultaneously_gives_the_true_shift_covector_and_all_spatial_metric_entries_on_every_tangent_to_the_same_section_without_any_extension_of_its_four_dimensional_stationary_clock
