import integration_tod3.SpinActualPhysicalHilbertUnitaryOverlap
import integration_tod3.SpinActualPlusCoordinateJet
import integration_tod3.SpinActualCommonCoreLimit

/-! Sum the true four scalar strong observations into the original
physical ℂ² spin norm. Its pointwise magnitude is Lipschitz in that
norm, so the amplitude is strongly convergent on every full cell. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinCompactness
open scoped Topology ContDiff BigOperators Matrix InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10500000

theorem actual_spin_hilbert_difference_eq_sum_actual_real_slots (z w : Spin) :
    ‖actualSpinHilbertOf z-actualSpinHilbertOf w‖^2=
      ∑ i : SpinRealSlot,(readSpinRealSlot z i-readSpinRealSlot w i)^2 := by
  rw [←show actualSpinHilbertOf (z-w)=actualSpinHilbertOf z-actualSpinHilbertOf w
    from map_sub actualSpinHilbertLinearRead z w,
    ←real_inner_self_eq_norm_sq,actual_spin_real_hilbert_pair]
  change sqSpin (z-w)=_
  rw [←actual_spin_components_sum_squares]
  exact Finset.sum_congr rfl (fun i _=>congrArg (fun r : ℝ=>r^2)
    (map_sub (actualReadSpinRealSlotLinear i) z w))

theorem actual_four_real_slots_strong_gives_same_spin_Hilbert_strong
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (q : ℕ→X→Spin) (z : X→Spin)
    (I : ∀ n i,Integrable (fun x=>(readSpinRealSlot (q n x) i-readSpinRealSlot (z x) i)^2) μ)
    (S : ∀ i,Tendsto (fun n=>∫ x,(readSpinRealSlot (q n x) i-readSpinRealSlot (z x) i)^2 ∂μ)
      atTop (𝓝 0)) :
    (∀ n,Integrable (fun x=>‖actualSpinHilbertOf (q n x)-actualSpinHilbertOf (z x)‖^2) μ) ∧
    Tendsto (fun n=>∫ x,‖actualSpinHilbertOf (q n x)-actualSpinHilbertOf (z x)‖^2 ∂μ) atTop (𝓝 0) := by
  let f := fun n i x=>(readSpinRealSlot (q n x) i-readSpinRealSlot (z x) i)^2
  have R (n : ℕ) : (fun x=>‖actualSpinHilbertOf (q n x)-actualSpinHilbertOf (z x)‖^2)=
      fun x=>∑ i : SpinRealSlot,f n i x :=
    funext (fun x=>actual_spin_hilbert_difference_eq_sum_actual_real_slots (q n x) (z x))
  have II (n : ℕ) : Integrable (fun x=>∑ i : SpinRealSlot,f n i x) μ :=
    integrable_finsetSum _ (fun i _=>I n i)
  have X (n : ℕ) : (∫ x,‖actualSpinHilbertOf (q n x)-actualSpinHilbertOf (z x)‖^2 ∂μ)=
      ∑ i : SpinRealSlot,∫ x,f n i x ∂μ := by
    rw [R,integral_finsetSum _ (fun i _=>I n i)]
  refine ⟨fun n=>(R n).symm ▸ II n,?_⟩
  simp_rw [X]
  have G := tendsto_finsetSum (s:=Finset.univ) (fun i _=>S i)
  simpa only [f,Finset.sum_const_zero] using G

theorem actual_spin_Hilbert_strong_gives_same_amplitude_strong
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (q : ℕ→X→ActualSpinHilbert) (z : X→ActualSpinHilbert)
    (meas : ∀ n,AEStronglyMeasurable (fun x=>(‖q n x‖-‖z x‖)^2) μ)
    (I : ∀ n,Integrable (fun x=>‖q n x-z x‖^2) μ)
    (S : Tendsto (fun n=>∫ x,‖q n x-z x‖^2 ∂μ) atTop (𝓝 0)) :
    (∀ n,Integrable (fun x=>(‖q n x‖-‖z x‖)^2) μ) ∧
    Tendsto (fun n=>∫ x,(‖q n x‖-‖z x‖)^2 ∂μ) atTop (𝓝 0) := by
  have B (n : ℕ) (x : X) : (‖q n x‖-‖z x‖)^2≤‖q n x-z x‖^2 := by
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact abs_norm_sub_norm_le _ _)
  have J (n : ℕ) : Integrable (fun x=>(‖q n x‖-‖z x‖)^2) μ :=
    (I n).mono' (meas n) (Eventually.of_forall fun x=>by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact B n x)
  exact ⟨J,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds S
    (Eventually.of_forall fun n=>integral_nonneg fun x=>sq_nonneg _)
    (Eventually.of_forall fun n=>integral_mono (J n) (I n) (B n))⟩

#print axioms actual_four_real_slots_strong_gives_same_spin_Hilbert_strong
#print axioms actual_spin_Hilbert_strong_gives_same_amplitude_strong
end
end EMClassification.Tod3.SpinClifford
