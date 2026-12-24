import TOD4_TOD5_S1_ACTUAL_THE_TRUE_FINITE_MANIFOLD_PARTITION_KEEPS_MASS_AND_ACTIVE_CLOSED_SUPPORT_IN_EACH_RECEIVING_CHART
import TOD4_TOD5_S1_ACTUAL_THE_SAME_SMOOTHED_CONORMAL_MARGIN_TRANSFERS_TO_EVERY_REAL_RECEIVING_CHART_WITH_ITS_OWN_INVERSE_NORM_R4

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology ContDiff
noncomputable section

def actualS1FixedClockLinearSwitch (A : SpaceModel→L[ℝ]SpaceModel) :
    ActualS1NativeProductModel→L[ℝ]ActualS1NativeProductModel :=
  (ContinuousLinearMap.fst ℝ ℝ SpaceModel).prod (A.comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel))

theorem actualS1_native_fixed_clock_linear_switch_has_no_extra_time_norm_price
    (A : SpaceModel→L[ℝ]SpaceModel) :
    ‖actualS1FixedClockLinearSwitch A‖≤max 1 ‖A‖ := by
  let J := actualS1FixedClockLinearSwitch A
  let M := max 1 ‖A‖
  apply J.opNorm_le_bound (zero_le_one.trans (le_max_left _ _))
  intro v
  have hd : ‖v.1‖≤‖v‖ := le_max_left _ _
  have sd : ‖v.2‖≤‖v‖ := le_max_right _ _
  have leM : 1≤M := le_max_left _ _
  change max ‖v.1‖ ‖A v.2‖≤M*‖v‖
  refine max_le (hd.trans ?_) (((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left sd (norm_nonneg _))).trans ?_)
  · simpa only [one_mul] using (mul_le_mul_of_nonneg_right leM (norm_nonneg v))
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)

set_option maxHeartbeats 6100000 in
/-- The inverse of a real chart transition needs a derivative
price only on the compact set where this local smoother's
partition weight can contribute. Both derivatives are the
actual fixed-clock switches. No estimate is required near a
chart boundary where that weight is already inactive. -/
theorem actualS1_a_genuine_active_closed_weight_support_pays_one_inverse_price_in_its_receiving_native_chart
    {Y : Type*} [TopologicalSpace Y]
    (e f : OpenPartialHomeomorph Y SpaceModel) (χ : Y→ℝ)
    (K : Set SpaceModel) (KC : IsCompact K) (KT : K⊆e.target)
    (supp : tsupport χ⊆f.source)
    (aD : ContDiffOn ℝ ∞ (e.symm.trans f) (e.symm.trans f).source)
    (bD : ContDiffOn ℝ ∞ (e.symm.trans f).symm (e.symm.trans f).target) :
    let a := e.symm.trans f
    ∃ L>0,∀ x∈K,x∈tsupport (χ∘e.symm)→
      x∈a.source∧
      let J := actualS1FixedClockLinearSwitch (fderiv ℝ a x)
      let I := actualS1FixedClockLinearSwitch (fderiv ℝ a.symm (a x))
      I.comp J=ContinuousLinearMap.id ℝ ActualS1NativeProductModel∧‖I‖≤L := by
  intro a
  let W := K∩tsupport (χ∘e.symm)
  have WC : IsCompact W := KC.inter_right (isClosed_tsupport _)
  have A : W⊆a.source := by
    intro x X
    have XT := KT X.1
    have XS := supp (actualS1_the_true_chart_inverse_preserves_active_closed_partition_support_inside_its_target e χ x XT X.2)
    change x∈(e.symm.trans f).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨XT,XS⟩
  have bC : ContinuousOn (fderiv ℝ a.symm) a.target :=
    bD.continuousOn_fderiv_of_isOpen a.open_target (by simp)
  have P : ContinuousOn (fun x=>‖fderiv ℝ a.symm (a x)‖) W :=
    (bC.comp (a.continuousOn.mono A) (fun _ X=>a.map_source (A X))).norm
  obtain ⟨C,B⟩ := WC.bddAbove_image P
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x X T
  have Y : x∈W := ⟨X,T⟩
  have XS := A Y
  have XG := a.map_source XS
  refine ⟨XS,?_⟩
  have S := (aD.contDiffAt (a.open_source.mem_nhds XS)).differentiableAt (by simp)
  have D := (bD.contDiffAt (a.open_target.mem_nhds XG)).differentiableAt (by simp)
  have M := D.hasFDerivAt.comp x S.hasFDerivAt
  have P : a.symm∘a=ᶠ[𝓝 x]id := by
    filter_upwards [a.open_source.eventually_mem XS] with z Z
    exact a.left_inv Z
  have eq := M.fderiv
  rw [P.fderiv_eq,(hasFDerivAt_id x).fderiv] at eq
  have read (v : SpaceModel) : fderiv ℝ a.symm (a x) (fderiv ℝ a x v)=v :=
    (congrArg (fun T : SpaceModel→L[ℝ]SpaceModel=>T v) eq).symm
  refine ⟨?_,(actualS1_native_fixed_clock_linear_switch_has_no_extra_time_norm_price _).trans (max_le_max le_rfl (B ⟨x,Y,rfl⟩))⟩
  apply ContinuousLinearMap.ext
  intro v
  change (v.1,fderiv ℝ a.symm (a x) (fderiv ℝ a x v.2))=(v.1,v.2)
  rw [read]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_native_fixed_clock_linear_switch_has_no_extra_time_norm_price
#print axioms EMClassification.Tod4.actualS1_a_genuine_active_closed_weight_support_pays_one_inverse_price_in_its_receiving_native_chart
