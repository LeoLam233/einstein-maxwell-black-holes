import TOD2_FORWARD_KN_ACTUAL_THE_INTRINSIC_STATIONARY_RANK_PULL_ACTS_ON_AN_ARBITRARY_PAIR_OF_GENUINE_TWO_FORMS_AS_THE_FULL_NATIVE_COMPLEX_FOUR_BY_FOUR_TRANSFER_FOR_THE_SAME_CLOCK_AND_METRIC_M91
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 SpinClifford StationaryRotation StationaryTransform
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
local notation "E" => SpaceTimeModel

def knActualPhysicalClockFreeHorizontalFaceRank (B:ChartBilinear) (T:E):E→L[ℝ]E:=
  ContinuousLinearMap.id ℝ E+ (-(1+B T T)⁻¹ • B T).smulRight T

theorem kn_actual_on_every_real_section_direction_the_original_unintegrated_rank_gives_the_same_intrinsic_clock_free_face_vector_independently_of_the_stationary_exterior_clock_jet_and_of_the_projective_denominator
    (B:ChartBilinear) (T:E) (dt:E→L[ℝ]ℝ) (d:ℝ) (dz:d≠0) (v:E) (hor:dt v=0):
    knActualOriginalSectionRankCLM T (knActualOriginalSectionPrimitiveCLM B T dt d) d v =
      knActualPhysicalClockFreeHorizontalFaceRank B T v:=by
  change v+(d⁻¹*(-(d/(1+B T T))*B T v+(1-d/(1+B T T))*dt v)) • T=
    v+(-(1+B T T)⁻¹*B T v) • T
  rw [hor,mul_zero,add_zero]
  have coef:d⁻¹*(-(d/(1+B T T))*B T v)= -(1+B T T)⁻¹*B T v:=by
    rw [div_eq_mul_inv]
    calc
      _=(d⁻¹*d)*(-(1+B T T)⁻¹*B T v):=by ring
      _= _:=by rw [inv_mul_cancel₀ dz,one_mul]
  rw [coef]

theorem kn_actual_both_real_and_imaginary_entries_of_a_projective_electrovac_two_form_restricted_to_the_genuine_section_have_a_clock_free_tensor_representative_in_both_columns_and_a_common_face_rank_with_the_metric
    (G B C:ChartBilinear) (T:E) (dt:E→L[ℝ]ℝ) (d:ℝ) (dz:d≠0) (c:ℂ)
    (L:SpaceModel→L[ℝ]E) (hor:∀u,dt (L u)=0):
    let R:=knActualOriginalSectionRankCLM T (knActualOriginalSectionPrimitiveCLM G T dt d) d
    let S:=knActualPhysicalClockFreeHorizontalFaceRank G T
    (R.comp L=S.comp L) ∧
      (knActualBilinearComplexRankReal B C R c).bilinearComp L L=
        (knActualBilinearComplexRankReal B C S c).bilinearComp L L ∧
      (knActualBilinearComplexRankImag B C R c).bilinearComp L L=
        (knActualBilinearComplexRankImag B C S c).bilinearComp L L ∧
      (knActualOriginalSectionTransformedMetricCLM G T dt d).bilinearComp L L=
        d • (G.bilinearComp S S).bilinearComp L L:=by
  intro R S
  have r(u:SpaceModel):R (L u)=S (L u):=
    kn_actual_on_every_real_section_direction_the_original_unintegrated_rank_gives_the_same_intrinsic_clock_free_face_vector_independently_of_the_stationary_exterior_clock_jet_and_of_the_projective_denominator G T dt d dz (L u) (hor u)
  refine ⟨ContinuousLinearMap.ext r,?_,?_,?_⟩
  · ext u v
    change c.re*B (R (L u)) (R (L v))-c.im*C (R (L u)) (R (L v))=
      c.re*B (S (L u)) (S (L v))-c.im*C (S (L u)) (S (L v))
    rw [r,r]
  · ext u v
    change c.im*B (R (L u)) (R (L v))+c.re*C (R (L u)) (R (L v))=
      c.im*B (S (L u)) (S (L v))+c.re*C (S (L u)) (S (L v))
    rw [r,r]
  · ext u v
    change d*G (R (L u)) (R (L v))=d*G (S (L u)) (S (L v))
    rw [r,r]
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_both_real_and_imaginary_entries_of_a_projective_electrovac_two_form_restricted_to_the_genuine_section_have_a_clock_free_tensor_representative_in_both_columns_and_a_common_face_rank_with_the_metric
