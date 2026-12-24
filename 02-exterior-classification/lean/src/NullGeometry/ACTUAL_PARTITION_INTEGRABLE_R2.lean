import TOD6_ACTUAL_PARTITION_POLARIZATION_R3
import TOD6_ACTUAL_WAVE_INTEGRABLE_R3

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actualNullAreaPartitionDivergence_support {w φ : M → ℝ} :
    support (H.actualNullAreaPartitionDivergence w φ) ⊆ tsupport w := by
  intro x hx
  by_contra hout
  have hw : w x = 0 := by
    by_contra h
    exact hout (subset_closure h)
  have hprod : tsupport (fun y => w y * φ y) ⊆ tsupport w :=
    closure_minimal (fun _ hy => subset_closure (fun h => hy (show _ = 0 by simp [h])))
      isClosed_closure
  have hA : H.actualNullAreaWave (fun y => w y * φ y) x = 0 := by
    by_contra h
    exact hout (hprod (H.actualNullAreaWave_support h))
  have hB : H.actualNullAreaWave w x = 0 := by
    by_contra h
    exact hout (H.actualNullAreaWave_support h)
  exact hx (by simp [actualNullAreaPartitionDivergence,hw,hA,hB])

variable [MeasurableSpace M] [BorelSpace M]

theorem actualNullAreaPartitionDivergence_integrable {w φ : M → ℝ}
    (hw : ContMDiff STModel 𝓘(ℝ) ∞ w) (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ)
    (hK : HasCompactSupport w) :
    Integrable (H.actualNullAreaPartitionDivergence w φ) H.actualLorentzVolume := by
  have hV : HasCompactSupport (H.actualNullAreaPartitionDivergence w φ) :=
    hK.of_isClosed_subset isClosed_closure
      (closure_minimal H.actualNullAreaPartitionDivergence_support isClosed_closure)
  have hc : Continuous (H.actualNullAreaPartitionDivergence w φ) :=
    (((H.actualNullAreaWave_continuous (hw.mul hφ)).add
      (hw.continuous.mul (H.actualNullAreaWave_continuous hφ))).sub
      (hφ.continuous.mul (H.actualNullAreaWave_continuous hw))).div_const 2
  let _ : IsLocallyFiniteMeasure H.actualLorentzVolume := H.actualLorentzVolume_locallyFinite
  exact hc.integrable_of_hasCompactSupport hV

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaPartitionDivergence_support
#print axioms EMClassification.ClassificationInput.actualNullAreaPartitionDivergence_integrable
