import integration_tod3.SpinActualUnreflectedGrowingRim
import integration_tod3.SpinActualOneSidedCompactTailCancellation

/-! The *same growing test* has zero spin current on every
nonselected tail, irrespective of its noncompact selected tail
support. Thus the absent reflected side stays identically zero
and the true remaining flux is O(τ). -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization PairedGeometry RestHarmonic SwitchedFlux
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_unreflected_one_true_far_end_where_spinor_is_zero_is_small
    {I : Type*} {l : Filter I}
    (F : ActualC30RMarkedSpinLift A) (τ t s : M→ℝ)
    (ψ : ∀ x,F.PhysicalFiber x) (Ψ : F.SmoothSection ψ)
    (τS : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x)
    (ts : restActualSpatialWrittenSmooth A t)
    (E Z : RestActualSpatialDivergenceField A)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (x : I→M) (off : ∀ᶠ k in l,x k∉F.sectionSupport ψ)
    (small : Tendsto (τ ∘ x) l (𝓝 0))
    (tR : ∀ᶠ k in l,0≤t (x k) ∧ t (x k)≤1)
    (C : ℝ)
    (bound : ∀ᶠ k in l,|E.pairing s (x k)|≤C ∧ |Z.pairing s (x k)|≤C) :
    let v := F.markedPhysicalSpinRegularizer τ ψ
    let J := F.markedSpinEnergyDivergenceField τ ψ τS τ₀ Ψ smooth sym
    let K := actualZeroSpatialDivergenceField A
    let W := actualPairedWrittenPhysicalSwitch v (fun _=>0) t
      (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).1
      (fun _=>contDiffOn_const) ts E Z sym tr
    Tendsto (fun k=>actualPhysicalPairedCutoffBoundary W J K s (x k)) l (𝓝 0) := by
  intro v J K W
  have price : ∀ᶠ k in l,|actualPhysicalPairedCutoffBoundary W J K s (x k)|≤(3*C)*τ (x k) := by
    filter_upwards [off,tR,bound] with k ok tk b
    have j0 : J.pairing s (x k)=0 := by
      unfold RestActualSpatialDivergenceField.pairing
      change (fderiv ℝ (s ∘ (A.chart (x k)).symm) (A.chart (x k) (x k)))
        (F.markedSpinEnergyVector τ ψ (x k) (A.chart (x k) (x k)))=0
      rw [F.actual_markedEnergyVector_zero_off_physical_spin_support τ ψ Ψ (A.memSource (x k)) ok,map_zero]
    have k0 : K.pairing s (x k)=0 := by
      unfold RestActualSpatialDivergenceField.pairing
      change (fderiv ℝ (s ∘ (A.chart (x k)).symm) (A.chart (x k) (x k))) 0=0
      exact map_zero _
    have ψ0 : ψ (x k)=F.realZero (x k) := not_ne_iff.mp (fun h=>ok (subset_closure h))
    have v2 : (v (x k))^2=τ (x k) := by
      unfold v ActualC30RMarkedSpinLift.markedPhysicalSpinRegularizer
      rw [ψ0,F.squaredNorm_realZero,source_f_square,zero_add,Real.sqrt_sq (τ₀ (x k)).le]
    have rr := actual_paired_physical_height_scalar_read_in_native_coordinates v (fun _=>0) t s
      (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).1
      (fun _=>contDiffOn_const) ts E Z sym tr (x k)
    change W.cutoffDerivativePairing s (x k)=
      pairedNormalFlux ((v (x k))^2) ((0:ℝ)^2) (t (x k)) (E.pairing s (x k)) (Z.pairing s (x k)) at rr
    unfold actualPhysicalPairedCutoffBoundary
    rw [j0,k0,add_zero,sub_zero,rr,v2,zero_pow (by decide : (2:ℕ)≠0)]
    simpa only [add_zero] using actual_scalar_paired_small_tail_current_price _ _ _ _ _ C
      (τ₀ (x k)).le le_rfl tk.1 tk.2 b.1 b.2
  have Q : Tendsto (fun k=>(3*C)*τ (x k)) l (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using small.const_mul (3*C)
  have D : Tendsto (fun k=>|actualPhysicalPairedCutoffBoundary W J K s (x k)|) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Q
      (Eventually.of_forall (fun _=>abs_nonneg _)) price
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using D)

#print axioms actual_unreflected_one_true_far_end_where_spinor_is_zero_is_small
end
end EMClassification.Tod3.SpinEnd