import _native_ldh_flux_15.C30RSeatFluxCompatFaceGram

/-! At the genuine compact corner the Killing vector is tangent
to the actual two-plane. The clock-free horizontal metric rank
preserves its entire normal plane, not merely a chosen null leg.
Thus the actual one-sided mixed zeros propagate to Ω against the
true h-normal and true tangent shift without dividing by N. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix SpinClifford
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

def actualNativeFiniteFaceRankMetric
    (B : ChartBilinear) (T : SpaceTimeModel) (D lam : ℝ) : ChartBilinear :=
  let α := B T
  let c := lam*(2+lam*B T T)/(1+lam*B T T)^2
  D • (B-c • α.smulRight α)

/-- This is the restriction of the original stationary transform to
a true section tangent. No four-dimensional time germ is used. -/
def actualNativeFiniteFaceTangentialRank
    (B : ChartBilinear) (T : SpaceTimeModel) (lam : ℝ) : SpaceTimeModel→L[ℝ]SpaceTimeModel :=
  ContinuousLinearMap.id ℝ SpaceTimeModel-((lam/(1+lam*B T T)) • B T).smulRight T

theorem actual_native_the_same_clock_free_rank_metric_pairs_the_actual_Killing_column_with_the_original_covector
    (B : ChartBilinear) (T V : SpaceTimeModel) (D lam : ℝ) (q : 1+lam*B T T≠0) :
    actualNativeFiniteFaceRankMetric B T D lam T V=(D/(1+lam*B T T)^2)*B T V := by
  have K : 1-lam*(2+lam*B T T)/(1+lam*B T T)^2*B T T=((1+lam*B T T)^2)⁻¹ := by
    field_simp [q]
    ring
  change D*(B T V-(lam*(2+lam*B T T)/(1+lam*B T T)^2)*(B T T*B T V))=_
  calc
    _=D*(1-lam*(2+lam*B T T)/(1+lam*B T T)^2*B T T)*B T V := by ring
    _=_ := by rw [K,div_eq_mul_inv]

theorem actual_native_the_same_finite_face_rank_metric_is_symmetric
    (B : ChartBilinear) (T : SpaceTimeModel) (D lam : ℝ)
    (sym : ∀ u v,B u v=B v u) (u v : SpaceTimeModel) :
    actualNativeFiniteFaceRankMetric B T D lam u v=actualNativeFiniteFaceRankMetric B T D lam v u := by
  change D*(B u v-(lam*(2+lam*B T T)/(1+lam*B T T)^2)*(B T u*B T v))=
    D*(B v u-(lam*(2+lam*B T T)/(1+lam*B T T)^2)*(B T v*B T u))
  rw [sym u v,mul_comm (B T u) (B T v)]

theorem actual_native_the_true_compact_corner_angle_plane_has_the_same_entire_normal_plane_in_the_original_and_horizontal_metric
    (B : ChartBilinear) (T ν : SpaceTimeModel) (D lam : ℝ) (D₀ : 0<D)
    (q : 1+lam*B T T≠0) (S : Submodule ℝ SpaceTimeModel) (TS : T∈S)
    (sym : ∀ u v,B u v=B v u) :
    (∀ v∈S,actualNativeFiniteFaceRankMetric B T D lam ν v=0) ↔ (∀ v∈S,B ν v=0) := by
  constructor
  · intro H v hv
    have TV := H T TS
    rw [actual_native_the_same_finite_face_rank_metric_is_symmetric B T D lam sym ν T,
      actual_native_the_same_clock_free_rank_metric_pairs_the_actual_Killing_column_with_the_original_covector
      B T ν D lam q] at TV
    have nz : D/(1+lam*B T T)^2≠0 := div_ne_zero D₀.ne' (pow_ne_zero _ q)
    have oT : B T ν=0 := (mul_eq_zero.mp TV).resolve_left nz
    have R := H v hv
    change D*(B ν v-(lam*(2+lam*B T T)/(1+lam*B T T)^2)*(B T ν*B T v))=0 at R
    rw [oT,zero_mul,mul_zero,sub_zero] at R
    exact (mul_eq_zero.mp R).resolve_left D₀.ne'
  · intro H v hv
    have oT : B T ν=0 := (sym T ν).trans (H T TS)
    change D*(B ν v-(lam*(2+lam*B T T)/(1+lam*B T T)^2)*(B T ν*B T v))=_
    rw [H v hv,oT,zero_mul,mul_zero,sub_zero,mul_zero]

theorem actual_native_the_real_section_rank_keeps_each_original_face_mixed_zero_for_the_same_true_normal_and_every_real_angle_tangent
    (B F : ChartBilinear) (T ν : SpaceTimeModel) (D lam : ℝ) (D₀ : 0<D)
    (q : 1+lam*B T T≠0) (S : Submodule ℝ SpaceTimeModel) (TS : T∈S)
    (sym : ∀ u v,B u v=B v u)
    (orth : ∀ v∈S,actualNativeFiniteFaceRankMetric B T D lam ν v=0)
    (mix : ∀ (n v : SpaceTimeModel),(∀ u∈S,B n u=0)→v∈S→F n v=0)
    (v : SpaceTimeModel) (vS : v∈S) :
    F (actualNativeFiniteFaceTangentialRank B T lam ν) (actualNativeFiniteFaceTangentialRank B T lam v)=0 := by
  have N := (actual_native_the_true_compact_corner_angle_plane_has_the_same_entire_normal_plane_in_the_original_and_horizontal_metric
    B T ν D lam D₀ q S TS sym).mp orth
  have oT : B T ν=0 := (sym T ν).trans (N T TS)
  have r : actualNativeFiniteFaceTangentialRank B T lam ν=ν := by
    change ν-(lam/(1+lam*B T T)*B T ν) • T=_
    rw [oT,mul_zero,zero_smul,sub_zero]
  have v' : actualNativeFiniteFaceTangentialRank B T lam v∈S := by
    change v-(lam/(1+lam*B T T)*B T v) • T∈S
    exact S.sub_mem vS (S.smul_mem _ TS)
  rw [r]
  exact mix ν _ N v'

#print axioms actual_native_the_true_compact_corner_angle_plane_has_the_same_entire_normal_plane_in_the_original_and_horizontal_metric
#print axioms actual_native_the_real_section_rank_keeps_each_original_face_mixed_zero_for_the_same_true_normal_and_every_real_angle_tangent
end
end EMClassification.Tod3.SpinEnd

