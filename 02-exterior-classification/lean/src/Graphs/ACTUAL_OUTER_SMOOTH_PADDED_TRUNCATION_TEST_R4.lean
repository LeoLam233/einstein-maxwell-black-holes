import TOD4_GRAPH_ACTUAL_OUTER_ZERO_FILLED_TRUNCATION_CONTINUOUS_R2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Function Filter MeasureTheory
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

def actualOuterSmoothTruncationMultiplier (B ε s : ℝ) : ℝ :=
  Real.smoothTransition ((s-B)/ε)+Real.smoothTransition ((-s-B)/ε)

def actualOuterSmoothTruncationTest (B ε : ℝ) (s : ℝ) : ℝ :=
  ∫ r in (0:ℝ)..s,actualOuterSmoothTruncationMultiplier B ε r

theorem actualOuter_same_smooth_truncation_test_derivative
    (B ε : ℝ) :
    ContDiff ℝ ∞ (actualOuterSmoothTruncationTest B ε) ∧
      ∀ s,HasDerivAt (actualOuterSmoothTruncationTest B ε)
        (actualOuterSmoothTruncationMultiplier B ε s) s := by
  let V := actualOuterSmoothTruncationMultiplier B ε
  have VC : ContDiff ℝ ∞ V :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).add
      (Real.smoothTransition.contDiff.comp ((contDiff_id.neg.sub contDiff_const).div_const _))
  have D (s : ℝ) : HasDerivAt (actualOuterSmoothTruncationTest B ε) (V s) s :=
    intervalIntegral.integral_hasDerivAt_right (VC.continuous.intervalIntegrable 0 s)
      (VC.continuous.continuousOn.stronglyMeasurableAtFilter isOpen_univ s (by simp))
      VC.continuous.continuousAt
  refine ⟨?_ ,D⟩
  apply contDiffOn_univ.mp
  apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_univ).mpr
  refine ⟨fun s _=>(D s).differentiableAt.differentiableWithinAt,?_⟩
  rw [show deriv (actualOuterSmoothTruncationTest B ε)=V from funext (fun s=>(D s).deriv)]
  exact VC.contDiffOn

theorem actualOuter_same_smooth_truncation_multiplier_zero_of_bounded_height
    (B ε s : ℝ) (ε0 : 0<ε) (S : |s|≤B) :
    actualOuterSmoothTruncationMultiplier B ε s=0 := by
  obtain ⟨L,U⟩ := abs_le.mp S
  have P : (s-B)/ε≤0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr U) ε0.le
  have N : (-s-B)/ε≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [L]) ε0.le
  simp only [actualOuterSmoothTruncationMultiplier,Real.smoothTransition.zero_of_nonpos P,
    Real.smoothTransition.zero_of_nonpos N,add_zero]

theorem actualOuter_same_smooth_truncation_test_zero_on_padded_collar
    (B ε s : ℝ) (ε0 : 0<ε) (S : |s|≤B) :
    actualOuterSmoothTruncationTest B ε s=0 := by
  have Q : ∀ r∈uIcc (0:ℝ) s,|r|≤B := by
    intro r R
    have B0 := (abs_nonneg s).trans S
    obtain ⟨L,U⟩ := abs_le.mp S
    apply abs_le.mpr
    rcases le_total (0:ℝ) s with H|H
    · rw [uIcc_of_le H] at R
      exact ⟨by linarith only [B0,R.1],R.2.trans U⟩
    · rw [uIcc_comm,uIcc_of_le H] at R
      exact ⟨L.trans R.1,R.2.trans B0⟩
  unfold actualOuterSmoothTruncationTest
  rw [show (∫ r in (0:ℝ)..s,actualOuterSmoothTruncationMultiplier B ε r)=
      (∫ _ in (0:ℝ)..s,(0:ℝ)) from by
        apply intervalIntegral.integral_congr
        exact fun r R=>actualOuter_same_smooth_truncation_multiplier_zero_of_bounded_height B ε r ε0 (Q r R),
    intervalIntegral.integral_zero]

theorem actualOuter_same_smooth_truncation_multiplier_unit_bound_and_eventual_exact
    (B s ε : ℝ) (B0 : 0<B) (ε0 : 0<ε) :
    (0≤actualOuterSmoothTruncationMultiplier B ε s ∧
      actualOuterSmoothTruncationMultiplier B ε s≤1) ∧
    (ε≤|s|-B→actualOuterSmoothTruncationMultiplier B ε s=1) := by
  have A : 0≤actualOuterSmoothTruncationMultiplier B ε s :=
    add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  by_cases H : 0≤s
  · have N : (-s-B)/ε≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [B0,H]) ε0.le
    refine ⟨⟨A,?_⟩,?_⟩
    · simp only [actualOuterSmoothTruncationMultiplier,Real.smoothTransition.zero_of_nonpos N,add_zero]
      exact Real.smoothTransition.le_one _
    · intro E
      rw [abs_of_nonneg H] at E
      have P : 1≤(s-B)/ε := (le_div_iff₀ ε0).mpr (by simpa only [one_mul] using E)
      simp only [actualOuterSmoothTruncationMultiplier,Real.smoothTransition.one_of_one_le P,
        Real.smoothTransition.zero_of_nonpos N,add_zero]
  · have P : (s-B)/ε≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [B0,lt_of_not_ge H]) ε0.le
    refine ⟨⟨A,?_⟩,?_⟩
    · simp only [actualOuterSmoothTruncationMultiplier,Real.smoothTransition.zero_of_nonpos P,zero_add]
      exact Real.smoothTransition.le_one _
    · intro E
      rw [abs_of_nonpos (le_of_not_ge H)] at E
      have N : 1≤(-s-B)/ε := (le_div_iff₀ ε0).mpr (by simpa only [one_mul] using E)
      simp only [actualOuterSmoothTruncationMultiplier,Real.smoothTransition.one_of_one_le N,
        Real.smoothTransition.zero_of_nonpos P,zero_add]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOuter_same_smooth_truncation_test_derivative
#print axioms EMClassification.Tod4.actualOuter_same_smooth_truncation_multiplier_zero_of_bounded_height
#print axioms EMClassification.Tod4.actualOuter_same_smooth_truncation_test_zero_on_padded_collar
#print axioms EMClassification.Tod4.actualOuter_same_smooth_truncation_multiplier_unit_bound_and_eventual_exact