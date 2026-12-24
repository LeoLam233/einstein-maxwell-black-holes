import integration_tod3.SpinActualTheTrueWeakOriginalSideSwitchedLawProvidesEverySeparateCompactGradientPairingWithoutAnExtraIntegrabilityPremise
import integration_tod3.SpinActualSameHalfLedgerCorePrice
import integration_tod3.PairedFluxBoundary

/-! Compact probes use both orders on the double. Growing probes
only use the original order: even a pure original growing trace
changes the rim by 2(1−t)·a·E★ if reversed, which need not vanish.
The one physical growing book is built from the original-order
weak law without requesting a reverse-order boundary cancellation. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000

theorem actual_spin_the_two_orders_of_a_pure_original_growing_trace_have_the_exact_leading_rim_difference
    (a t E Z : ℝ) (a₀ : 0≤a) (t₀ : 0≤t) (t₁ : t≤1) :
    pairedNormalFlux a 0 t E Z-pairedNormalFlux 0 a t E Z=2*(1-t)*a*E := by
  have low : -a≤t*a := (neg_nonpos.mpr a₀).trans (mul_nonneg t₀ a₀)
  have high : t*a≤a := (mul_le_mul_of_nonneg_right t₁ a₀).trans_eq (one_mul a)
  unfold pairedNormalFlux
  rw [sub_zero,add_zero,zero_sub,zero_add,max_eq_left high,max_eq_right low]
  ring

theorem actual_spin_the_growing_original_rim_exceeds_the_reversed_rim_when_the_original_electric_trace_is_positive
    (a t E Z : ℝ) (a₀ : 0<a) (t₀ : 0≤t) (t₁ : t<1) (E₀ : 0<E) :
    pairedNormalFlux 0 a t E Z<pairedNormalFlux a 0 t E Z := by
  apply sub_pos.mp
  rw [actual_spin_the_two_orders_of_a_pure_original_growing_trace_have_the_exact_leading_rim_difference a t E Z a₀.le t₀ t₁.le]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr t₁)) a₀) E₀

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [IsManifold CutModel ∞ M] [T2Space M] [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M]
  {A : ActualSpatialMetricAtlas M}

def ActualSpinEndHeightCover.actual_growing_original_order_book_from_its_one_weak_law_and_the_single_true_rim_cancellation
    (D : ActualSpinEndHeightCover M I) (W : Set M) (ρ : M→M) (J : ℕ→RestActualSpatialDivergenceField A) (src : ℕ→M→ℝ)
    (d : ℕ→M→ℝ) (j : ℕ→M→SpaceModel)
    (tested : ∀ n,ActualPhysicalCompactSwitchStokes (A:=A) (d n) (j n))
    (compatible : ∀ φ:M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (limits : ∀ n i,Tendsto (actualDoubleCutoffSpinSwitchDifference (j n) (J n) D.height) (D.markedEndFilter i) (𝓝 0))
    (nonnegative : ∀ n x,x∈W→0≤actualDoubleSwitchedBulk (d n) (J n) (src n) x+
      actualDoubleSwitchedBulk (d n) (J n) (src n) (ρ x)) :
    ActualSingleHalfGrowingLedger D W ρ J src := by
  refine ⟨d,j,tested,?_,fun n i=>D.same_marked_end_limit_uniform i _ (limits n i),nonnegative⟩
  intro n m
  have h : 1≤actualC30RSpinCutoffScale m := by
    have n₀ : 0≤(m:ℝ) := Nat.cast_nonneg m
    unfold actualC30RSpinCutoffScale
    linarith only [n₀]
  obtain ⟨sm,K,_⟩ := D.actual_cutoffs_with_original_support (actualC30RSpinCutoffScale m) h
  exact (actual_spin_any_true_compact_weak_switched_law_already_supplies_its_separate_physical_test_gradient_integrability
    (d n) (j n) (tested n) compatible (D.markedCutoff m) (compatible _ sm) K).2

#print axioms actual_spin_the_two_orders_of_a_pure_original_growing_trace_have_the_exact_leading_rim_difference
#print axioms actual_spin_the_growing_original_rim_exceeds_the_reversed_rim_when_the_original_electric_trace_is_positive
#print axioms ActualSpinEndHeightCover.actual_growing_original_order_book_from_its_one_weak_law_and_the_single_true_rim_cancellation
end
end EMClassification.Tod3.SpinEnd
