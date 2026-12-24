import integration_tod3.SpinActualMarkedDiracSmooth
import integration_tod3.SpinActualMarkedHilbertMeasurable
import integration_tod3.SpinActualWeightedDiracDensity

/-! A compact true test gives an element of the actual physical
weighted L² target for the true global Dirac. The density uses
the same spatial metric volume and no abstract Hilbert proxy for D. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinWeak
open scoped Topology ContDiff BigOperators Matrix NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8800000

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [LocallyCompactSpace M] [Nonempty M]
  {A : ActualSpatialMetricAtlas M}

namespace ActualSpinBorelPartition

theorem actual_readHilbert_smooth_compact_weighted_memLp (B : ActualSpinBorelPartition A)
    (F : ActualC30RMarkedSpinLift A) {s : ∀ x,F.PhysicalFiber x}
    (H : F.SmoothSection s) (K : IsCompact (F.sectionSupport s)) (w : M→ℝ≥0)
    (wc : Continuous w) :
    MemLp (B.readHilbert F s) 2 (SpinWeightedMeasure A.volume w) := by
  have sm := B.readHilbert_measurable_of_written_continuous F s (fun p i=>(H p i).continuousOn)
  have sq := F.physical_squaredNorm_continuous_from_native_tests s (fun p i=>(H p i).continuousOn)
  let W := fun x=>(w x:ℝ)*F.squaredNorm (s x)
  have CW : Continuous W := (NNReal.continuous_coe.comp wc).mul sq
  have HS : HasCompactSupport W := by
    apply K.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra h
    have E : s x=F.realZero x := not_ne_iff.mp (fun hn=>h (subset_closure hn))
    exact hx (by unfold W; rw [E,F.squaredNorm_realZero,mul_zero])
  let _ : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  have I : Integrable W A.volume := CW.integrable_of_hasCompactSupport HS
  apply (memLp_two_iff_integrable_sq_norm sm.stronglyMeasurable.aestronglyMeasurable).mpr
  unfold SpinWeightedMeasure
  rw [integrable_withDensity_iff_integrable_coe_smul wc.measurable]
  convert I using 1
  funext x
  change (w x:ℝ)*‖B.readHilbert F s x‖^2=(w x:ℝ)*F.squaredNorm (s x)
  rw [B.readHilbert_norm_sq_same_fibre F s]

theorem actual_physical_Dirac_compact_test_in_weighted_L2 (B : ActualSpinBorelPartition A)
    (F : ActualC30RMarkedSpinLift A) {s : ∀ x,F.PhysicalFiber x}
    (H : F.SmoothSection s) (K : IsCompact (F.sectionSupport s))
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (weight : M→ℝ≥0) (weightc : Continuous weight) (positive : ∀ x,0<weight x) :
    MemLp (B.readHilbert F (F.physicalDirac s)) 2 (SpinWeightedMeasure A.volume (fun x=>(weight x)⁻¹)) := by
  have ic : Continuous (fun x=>(weight x)⁻¹) := weightc.inv₀ (fun x=>(positive x).ne')
  exact B.actual_readHilbert_smooth_compact_weighted_memLp F
    (F.physicalDirac_preserves_actual_smoothness H smooth)
    (K.of_isClosed_subset isClosed_closure (F.physicalDirac_does_not_expand_support s)) _ ic

def actualWeightedDiracValue (B : ActualSpinBorelPartition A)
    (F : ActualC30RMarkedSpinLift A) (s : ∀ x,F.PhysicalFiber x)
    (H : F.SmoothSection s) (K : IsCompact (F.sectionSupport s))
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (weight : M→ℝ≥0) (weightc : Continuous weight) (pos : ∀ x,0<weight x) :
    SpinWeightedL2 ActualSpinHilbert A.volume (fun x=>(weight x)⁻¹) :=
  (B.actual_physical_Dirac_compact_test_in_weighted_L2 F H K smooth weight weightc pos).toLp _

theorem actualWeightedDiracValue_reads_same_physical_spinor (B : ActualSpinBorelPartition A)
    (F : ActualC30RMarkedSpinLift A) (s : ∀ x,F.PhysicalFiber x)
    (H : F.SmoothSection s) (K : IsCompact (F.sectionSupport s))
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (weight : M→ℝ≥0) (weightc : Continuous weight) (pos : ∀ x,0<weight x) :
    (B.actualWeightedDiracValue F s H K smooth weight weightc pos : M→ActualSpinHilbert)=ᵐ[
      SpinWeightedMeasure A.volume (fun x=>(weight x)⁻¹)] B.readHilbert F (F.physicalDirac s) :=
  MemLp.coeFn_toLp _

#print axioms actual_readHilbert_smooth_compact_weighted_memLp
#print axioms actual_physical_Dirac_compact_test_in_weighted_L2
#print axioms actualWeightedDiracValue_reads_same_physical_spinor
end ActualSpinBorelPartition
end
end EMClassification.Tod3.SpinClifford