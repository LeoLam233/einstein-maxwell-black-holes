import integration_tod3.SpinActualTheExactGenuineNegativeHalfInheritsTheOriginalNativeSpinStructureThroughTheActualDoubleReflectionR4
import integration_tod3.SpinActualTheProperCopyHalfTurnPreservesTheOriginalSpinBundleAndPaysItsNativeCanonicalCoframesOnBothHalvesAndTheSeam

/-! An actual reflected finite double does not supply an independent
Spin structure on its copied half. The physical two-page chart
identification copies the one original lift. The fixed first-axis
unit half-turn restores the native single-axis orientation convention
without changing the underlying physical copy or its metric. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

universe u v
variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]

theorem one_original_marked_spin_lift_registers_both_actual_double_restrictions_with_the_same_canonical_coframes_after_the_genuine_copy_half_turn
    {U : Set M} (Uo : IsOpen U) [Nonempty U]
    (A : ActualSpatialMetricAtlas M) (orientation : RestActualSpatialClosedOrientedTwo A)
    (e : U≃ₜ N) (C : ActualSpatialMetricAtlas N) (F : ActualC30RMarkedSpinLift C)
    (ρ : M≃ₜ M) (inv : ∀x,ρ (ρ x)=x)
    (chart : ∀p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e C p)
    (metric : ∀p : U,A.metric p.val=C.metric (e p))
    (chartCopy : ∀p : U,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans
      (actualSpinOriginalChartInThePositiveHalf U Uo e C p))
    (metricCopy : ∀p : U,A.metric (ρ p.val)=C.metric (e p)) :
    let V := ρ ⁻¹' U
    let Vo := Uo.preimage ρ.continuous
    let J := actualSpinTheTrueCopiedHalfHomeomorph U ρ
    letI : Nonempty V := ⟨J.symm (Classical.choice inferInstance)⟩
    (∀p : U,∀ y∈((A.restrictOpen U Uo).chart p).target,
      F.coframe (e p) y=actualPhysicalOrientedSpinCoframe (orientation.sign p.val y) (A.metric p.val y)) →
    (∀p : V,∀ y∈((A.restrictOpen V Vo).chart p).target,
      F.coframe (e (J p)) y=actualPhysicalOrientedSpinCoframe (-orientation.sign p.val y) (A.metric p.val y)) →
    ∃ (G : ActualC30RMarkedSpinLift (A.restrictOpen U Uo))
      (K : ActualC30RMarkedSpinLift (A.restrictOpen V Vo)),
      (∀p : U,∀ y∈((A.restrictOpen U Uo).chart p).target,
        G.coframe p y=actualPhysicalOrientedSpinCoframe (orientation.sign p.val y) (A.metric p.val y)) ∧
      (∀p : V,∀ y∈((A.restrictOpen V Vo).chart p).target,
        K.coframe p y=actualPhysicalOrientedSpinCoframe (orientation.sign p.val y) (A.metric p.val y)) ∧
      (∀p q x : U,G.lift p q x=F.lift (e p) (e q) (e x)) ∧
      (∀p q x : V,K.lift p q x=actualSpinChartConstantGaugeTransition
        actualSpinCopyFirstAxisHalfTurn actualSpinCopyFirstAxisHalfTurn (F.lift (e (J p)) (e (J q)) (e (J x)))) := by
  intro V Vo J positive negative
  letI : Nonempty V := ⟨J.symm (Classical.choice inferInstance)⟩
  obtain ⟨G,K,gf,kf,gl,kl⟩ :=
    actual_spin_the_genuine_original_and_copied_half_charts_automatically_register_both_physical_spin_lifts_with_one_original_set_of_quaternions
      Uo A e C F ρ inv chart metric chartCopy metricCopy
  let Q : V→NativeSpinQuaternion := fun _=>actualSpinCopyFirstAxisHalfTurn
  have unitQ : ∀p,nativeSpinQNorm (Q p)=1 :=
    fun _=>actual_spin_the_copy_first_axis_half_turn_is_a_true_unit_quaternion
  let K' := K.actualChartConstantGauge Q unitQ
  refine ⟨G,K',?_,?_,gl,?_⟩
  · intro p y hy
    rw [gf p y]
    exact positive p y hy
  · intro p y hy
    change nativeSpinQMatrix actualSpinCopyFirstAxisHalfTurn * K.coframe p y=_
    rw [kf p y,negative p y hy]
    simpa only [neg_neg] using
      actual_spin_the_copy_first_axis_half_turn_corrects_the_full_coframe_negation_to_the_native_single_axis_sign
        (-orientation.sign p.val y) (A.metric p.val y)
  · intro p q x
    change actualSpinChartConstantGaugeTransition actualSpinCopyFirstAxisHalfTurn
      actualSpinCopyFirstAxisHalfTurn (K.lift p q x)=_
    rw [kl p q x]

#print axioms one_original_marked_spin_lift_registers_both_actual_double_restrictions_with_the_same_canonical_coframes_after_the_genuine_copy_half_turn
end
end EMClassification.Tod3.SpinEnd

