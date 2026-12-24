import C30RSeatSpin.OriginalPhysicalTheFinalSectionClockAndItsClockFreeRankMetricUseExactlyTheSameUnitNormalWithTheTrueErnstLapseFactorR2
import _native_ldh_flux_15.C30RSeatFluxCompatFaceRank

/-! On the real tangent columns of the selected final graph, the
global projective horizontal map is exactly the local clock-free map.
The stationary covector in the global sharp metric is therefore
the very local covector divided by the original q. Its coefficient
is not d/q², which is the *unconjugated* clock-free pairing. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Tod4 Recovery StationaryRicci StationaryTransform ChartCovariance SpinEnd
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem the_actual_final_section_tangent_reads_both_the_true_clock_free_rank_and_the_literally_same_stationary_covector
    (B : ChartBilinear) (T : SpaceTimeModel) (dt : SpaceTimeModel→L[ℝ]ℝ) (d : ℝ)
    (dn : d≠0) (qn : 1+B T T≠0) (ct : dt T=1)
    (sym : ∀a b,B a b=B b a) :
    let q := 1+B T T
    let R := knActualOriginalSectionRankCLM T (knActualOriginalSectionPrimitiveCLM B T dt d) d
    let G := knActualOriginalSectionTransformedMetricCLM B T dt d
    ∀v,dt v=0→R v=v-(B T v/q) • T ∧ G T v=B T v/q := by
  intro q R G v hv
  have qnz : q≠0 := qn
  have rank : R v=v-(B T v/q) • T := by
    change v+(d⁻¹*(-(d/q)*B T v+(1-d/q)*dt v)) • T=v-(B T v/q) • T
    rw [hv,mul_zero,add_zero]
    have h : d⁻¹*(-(d/q)*B T v)= -(B T v/q) := by field_simp [dn,qnz] <;> ring
    rw [h,neg_smul,sub_eq_add_neg]
  let P:=ContinuousLinearMap.id ℝ SpaceTimeModel+(((q/d-1) • dt).smulRight T)
  let G₀:=nativeOriginalEndCylinderRankForm B T d
  obtain ⟨pair,toP,TP,_⟩ :=
    the_same_final_section_unit_normal_and_Killing_lapse_are_read_in_its_clock_free_rank_metric_by_the_exact_original_stationary_clock_factor
      B T dt d dn qn ct sym
  have atV : P v=v := toP v hv
  have atT : P T=(q/d) • T := TP
  have C : G₀ T v=(d/q^2)*B T v := by
    simpa only [G₀,q,nativeOriginalEndCylinderRankForm,actualNativeFiniteFaceRankMetric,one_mul] using
      (actual_native_the_same_clock_free_rank_metric_pairs_the_actual_Killing_column_with_the_original_covector B T v d 1
        (by simpa only [one_mul] using qn))
  refine ⟨rank,?_⟩
  have same : G T v=G₀ (P T) (P v) := pair T v
  rw [same,atT,atV,map_smul,_root_.smul_apply,smul_eq_mul,C]
  field_simp [qnz,dn] <;> ring

#print axioms the_actual_final_section_tangent_reads_both_the_true_clock_free_rank_and_the_literally_same_stationary_covector
end
end EMClassification.Tod3.C30RSeatFlux
