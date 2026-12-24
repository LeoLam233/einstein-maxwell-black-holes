import integration_tod3.SpinActualGrowingRegularizerGap
import integration_tod3.SpinActualOriginalHalfGrowingCore

/-! Rescaling by the actual compact-core mass does not spend
additional geometric defect. This is the same spinor sequence
and the same folded scalar defect, not a new L² input. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 PairedGeometry SpinEnd EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_normalized_core_spinor_stays_below_same_regularizer_square
    (F : ActualC30RMarkedSpinLift A) (μ : Measure M) (τ : M→ℝ)
    (ψ : ∀ x,F.PhysicalFiber x) (x : M) (τ₀ : 0<τ x) :
    (F.markedPhysicalSpinNorm (F.actualGrowingCoreUnitSpinor μ τ ψ) x)^2≤
      (F.markedPhysicalSpinRegularizer τ ψ x)^2 := by
  let F₀ := F.markedPhysicalSpinRegularizer τ ψ x
  let a := F.actualGrowingCoreAmplitude τ ψ x
  let c := F.actualGrowingCoreRescale μ τ ψ
  have p := F.actual_growing_core_rescale_positive_le_one μ τ ψ
  have A₀ : 0≤a := Real.sqrt_nonneg _
  have c2 : c^2≤1 := by
    have J := pow_le_pow_left₀ p.1.le p.2 2
    simpa only [one_pow] using J
  have exactAmp :
      F.markedPhysicalSpinNorm (F.actualGrowingCoreUnitSpinor μ τ ψ) x=c*a := by
    change F.markedPhysicalSpinNorm (F.sectionRealMul (fun _=>c) (F.markedPhysicalNormalizedSpinor τ ψ)) x=_
    rw [F.actual_marked_physical_spin_norm_mul_real,abs_of_pos p.1]
    rfl
  rw [exactAmp,mul_pow]
  have J := mul_le_mul_of_nonneg_right c2 (sq_nonneg a)
  rw [one_mul] at J
  have G : 0≤F₀^2-a^2 := (F.actual_growing_regularizer_gap_same_physical_amplitude τ ψ x τ₀).2.1
  exact J.trans (sub_nonneg.mp G)

theorem actual_same_original_folded_geometric_defect_pays_core_normalized_spinor
    (F : ActualC30RMarkedSpinLift A) (μ : Measure M) (U : Set M) (Um : MeasurableSet U)
    (τ : ℕ→M→ℝ) (ψ : ℕ→(∀ x,F.PhysicalFiber x)) (τ₀ : ∀ n x,0<τ n x)
    (S : M→ActualPairSlot) (P : ℕ→M→ℝ) (C : ℝ) (C₀ : 0≤C)
    (PI : ∀ n,IntegrableOn (P n) U μ) (P₀ : ∀ n x,x∈U→0≤P n x)
    (PL : Tendsto (fun n=>∫ x in U,P n x ∂μ) atTop (𝓝 0))
    (old : ∀ n x,x∈U→(F.markedPhysicalSpinRegularizer (τ n) (ψ n) x)^2*
      defectQuadratic (S x)≤C*P n x) :
    let q := fun n x=>F.markedPhysicalSpinNorm (F.actualGrowingCoreUnitSpinor (μ.restrict U) (τ n) (ψ n)) x
    let e := fun n x=>defectQuadratic (S x)*(q n x)^2
    (∀ n,AEStronglyMeasurable (e n) (μ.restrict U)) →
      (∀ n,IntegrableOn (e n) U μ) ∧
      Tendsto (fun n=>∫ x in U,e n x ∂μ) atTop (𝓝 0) := by
  intro q e em
  have ds (x : M) : 0≤defectQuadratic (S x) := by
    unfold defectQuadratic
    exact add_nonneg (add_nonneg (add_nonneg (S x).K_nonneg (norm_sq3_nonneg _))
      (norm_sq3_nonneg _)) (norm_sq3_nonneg _)
  have price (n : ℕ) (x : M) (hx : x∈U) : 0≤e n x ∧ e n x≤C*P n x := by
    refine ⟨mul_nonneg (ds x) (sq_nonneg _),?_⟩
    have L := F.actual_normalized_core_spinor_stays_below_same_regularizer_square
      (μ.restrict U) (τ n) (ψ n) x (τ₀ n x)
    change defectQuadratic (S x)*(q n x)^2≤_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right L (ds x)).trans (old n x hx)
  have G := actual_growing_subprice_vanishes_on_original_measurable_core μ U U Um Um
    Subset.rfl P e C C₀ PI P₀ (fun n=>∫ x in U,P n x ∂μ) (fun _=>le_rfl) PL em price
  exact ⟨G.1,G.2.2⟩

#print axioms actual_normalized_core_spinor_stays_below_same_regularizer_square
#print axioms actual_same_original_folded_geometric_defect_pays_core_normalized_spinor
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford
