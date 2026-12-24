import integration_tod3.SpinActualFourSlotsStrongAmplitude
import integration_tod3.SpinActualMarkedGrowingRellichPacket

/-! Changing from the local Cholesky computation frame to the
marked spin frame uses one genuine unit quaternion. It preserves
the whole strong norm, and all four rotated slots therefore
retain the same strong convergence. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinCompactness
open scoped Topology ContDiff BigOperators InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9400000

theorem actual_one_fixed_unit_spin_rotation_preserves_Hilbert_difference
    (Q : NativeSpinQuaternion) (Q₁ : nativeSpinQNorm Q=1) (u v : Spin) :
    ‖actualSpinHilbertOf (nativeSpinQAction Q u)-actualSpinHilbertOf (nativeSpinQAction Q v)‖^2=
      ‖actualSpinHilbertOf u-actualSpinHilbertOf v‖^2 := by
  let T := actualSpinHilbertQIsometry Q Q₁
  rw [←actualSpinHilbertQIsometry_at_true_spinor Q Q₁ u,←actualSpinHilbertQIsometry_at_true_spinor Q Q₁ v]
  change ‖T (actualSpinHilbertOf u)-T (actualSpinHilbertOf v)‖^2=_
  rw [←map_sub,T.norm_map]

theorem actual_native_four_slots_strong_after_one_unit_spin_rotation
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (Q : NativeSpinQuaternion) (Q₁ : nativeSpinQNorm Q=1)
    (u : ℕ→X→Spin) (z : X→Spin)
    (D : ∀ n i,Integrable (fun x=>(readSpinRealSlot (u n x) i-readSpinRealSlot (z x) i)^2) μ)
    (S : ∀ i,Tendsto (fun n=>∫ x,(readSpinRealSlot (u n x) i-readSpinRealSlot (z x) i)^2 ∂μ) atTop (𝓝 0)) :
    let w := fun n i x=>(readSpinRealSlot (nativeSpinQAction Q (u n x)) i-
      readSpinRealSlot (nativeSpinQAction Q (z x)) i)^2
    (∀ n i,AEStronglyMeasurable (w n i) μ) →
      (∀ n i,Integrable (w n i) μ) ∧
      ∀ i,Tendsto (fun n=>∫ x,w n i x ∂μ) atTop (𝓝 0) := by
  intro w wm
  obtain ⟨I,L⟩ := actual_four_real_slots_strong_gives_same_spin_Hilbert_strong μ u z D S
  let e := fun n x=>‖actualSpinHilbertOf (u n x)-actualSpinHilbertOf (z x)‖^2
  have p (n : ℕ) (i : SpinRealSlot) (x : X) : w n i x≤e n x := by
    unfold w e
    rw [←actual_one_fixed_unit_spin_rotation_preserves_Hilbert_difference Q Q₁ (u n x) (z x),
      actual_spin_hilbert_difference_eq_sum_actual_real_slots]
    exact Finset.single_le_sum (fun k _=>sq_nonneg
      (readSpinRealSlot (nativeSpinQAction Q (u n x)) k-readSpinRealSlot (nativeSpinQAction Q (z x)) k))
      (Finset.mem_univ i)
  have J (n : ℕ) (i : SpinRealSlot) : Integrable (w n i) μ :=
    (I n).mono' (wm n i) (ae_of_all _ fun x=>by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact p n i x)
  exact ⟨J,fun i=>tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds L
    (Eventually.of_forall fun n=>integral_nonneg fun _=>sq_nonneg _)
    (Eventually.of_forall fun n=>integral_mono (J n i) (I n) (p n i))⟩

#print axioms actual_one_fixed_unit_spin_rotation_preserves_Hilbert_difference
#print axioms actual_native_four_slots_strong_after_one_unit_spin_rotation
end
end EMClassification.Tod3.SpinClifford
