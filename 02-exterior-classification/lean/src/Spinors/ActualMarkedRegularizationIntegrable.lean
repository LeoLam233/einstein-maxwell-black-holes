import integration_tod3.SpinActualMarkedRegularizationWeight
import integration_tod3.SpinActualMarkedCylindricalVolume

/-! C30R L4859 and L4948: integrability of the same physical
weight and its derivative on the actual finite cylindrical ends.
The compact core is included in the same measure. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford
open scoped Topology ContDiff NNReal Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]
  [T2Space M] [LocallyCompactSpace M] {A : ActualSpatialMetricAtlas M}

namespace ActualSpinEndHeightCover

def markedPhysicalRegularizationDensity (D : ActualSpinEndHeightCover M I)
    (F : ActualC30RMarkedSpinLift A) (x : M) : ℝ :=
  let weight := fun y=>(D.markedWeight y:ℝ)
  let dw := F.actualOwnScalarGradient weight x
  weight x+dot dw dw/weight x

theorem actual_marked_physical_regularization_density_integrable
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (b C : ℝ)
    (native : ∀ i x,x∈D.tail i→2<D.depth i x→
      ∃ p,∃ _ : x∈(A.chart p).source,
        let g := F.nativeScalarGradient p (D.depth i ∘ (A.chart p).symm) (A.chart p x)
        dot g g≤b^2)
    (endVol : ∀ (i : I) (k : ℕ),A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}
      ≤ENNReal.ofReal C) :
    Integrable (D.markedPhysicalRegularizationDensity F) A.volume := by
  let _ : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  obtain ⟨V,_,vol⟩ := D.actual_unit_height_slabs_of_same_marked_ends A.volume C endVol
  obtain ⟨Q,_,bounds⟩ := D.actual_global_height_gradient_length_bounded F inverse b native
  let a := F.physicalScalarGradientLength D.height
  have ac := F.actualPhysicalScalarGradientLength_continuous D.height
    (actual_smooth_physical_scalar_reads_native inverse D.height_smooth)
  have a₀ (x : M) : 0≤a x := Real.sqrt_nonneg _
  have Vol (k : ℕ) : A.volume (D.height ⁻¹' Ico (k:ℝ) ((k:ℝ)+1))≤ENNReal.ofReal V :=
    (measure_mono (preimage_mono Ico_subset_Icc_self)).trans (vol k)
  have U := actual_spin_regularization_weight_integrable_on_original_end_measure A.volume D.height a
    D.height_smooth.continuous.measurable ac.aestronglyMeasurable Q V D.height_nonnegative a₀ bounds Vol
  exact U.congr (ae_of_all _ (fun x=>(D.actual_regularization_density_is_same_physical_gradient F inverse x).symm))

#print axioms actual_marked_physical_regularization_density_integrable
end ActualSpinEndHeightCover
end
end EMClassification.Tod3.SpinEnd
