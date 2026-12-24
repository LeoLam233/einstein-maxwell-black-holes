import TOD6_ACTUAL_PARTITION_INTEGRABLE_R2
import NULL_AREA_ACTUAL_VOLUME_AFFINE_INTEGRAL_R2

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Exact signed integration of the original divergence of w times
the physical gradient, in the actual affine graph box. -/
theorem actualNullAreaPartitionDivergence_affine_integral {w φ : M → ℝ}
    (hw : ContMDiff STModel 𝓘(ℝ) ∞ w) (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ)
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    {A : Set SpaceTimeModel} (hA : MeasurableSet A)
    (hReg : MapsTo (fun z => z₀+L z) A (extChartAt STModel p).target) :
    let e := extChartAt STModel p
    let F := fun y : SpaceTimeModel => z₀+L y
    let X := e.symm ∘ F
    let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
    (∫ x in X '' A, H.actualNullAreaPartitionDivergence w φ x ∂H.actualLorentzVolume) =
      ∫ z in A, chartVolumeDensity G z * chartVectorDivergence G (fun y => w (X y) • chartGradient G (φ ∘ X) y) z := by
  let e := extChartAt STModel p
  let F := fun y : SpaceTimeModel => z₀+L y
  let X := e.symm ∘ F
  let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
  let Q := L.toHomeomorph.trans (Homeomorph.addLeft z₀)
  have hF_eq : (Q : SpaceTimeModel → SpaceTimeModel) = F := rfl
  have hF : MeasurableSet (F '' A) := by
    have he : F '' A = Q.symm ⁻¹' A := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        change Q.symm (F z) ∈ A
        rw [← hF_eq,Q.symm_apply_apply]
        exact hz
      · intro hx
        refine ⟨Q.symm x,hx,?_⟩
        rw [← hF_eq,Q.apply_symm_apply]
    rw [he]
    exact hA.preimage Q.symm.continuous.measurable
  have hxmap : X '' A = e.symm '' (F '' A) := image_comp e.symm F A
  have hT : F '' A ⊆ e.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact hReg hz
  have hX : MeasurableSet (X '' A) := by
    rw [hxmap]
    exact nullArea_regular_image_borel (nullAreaRealExtOpenChart p).symm hF hT
  have hXs : X '' A ⊆ e.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact e.map_target (hReg hz)
  have hEq : e '' (X '' A) = F '' A := by
    rw [hxmap]
    ext y
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      rw [e.right_inv (hT hu)]
      exact hu
    · intro h
      exact ⟨e.symm y,⟨y,h,rfl⟩,e.right_inv (hT h)⟩
  have hDom : F ⁻¹' (e '' (X '' A)) = A := by
    rw [hEq,← hF_eq]
    exact preimage_image_eq _ Q.injective
  have hi := H.actualLorentzVolume_affine_chart_integral p z₀ L hX hXs
    (H.actualNullAreaPartitionDivergence w φ)
    (show Measurable (H.actualNullAreaPartitionDivergence w φ) from by
      unfold actualNullAreaPartitionDivergence
      exact ((((H.actualNullAreaWave_continuous (hw.mul hφ)).add
        (hw.continuous.mul (H.actualNullAreaWave_continuous hφ))).sub
        (hφ.continuous.mul (H.actualNullAreaWave_continuous hw))).div_const 2).measurable)
  change (∫ x in X '' A, H.actualNullAreaPartitionDivergence w φ x ∂H.actualLorentzVolume) =
      ∫ z in A, chartVolumeDensity G z * chartVectorDivergence G (fun y => w (X y) • chartGradient G (φ ∘ X) y) z
  rw [hi]
  change (∫ z in F ⁻¹' (e '' (X '' A)), chartVolumeDensity G z * H.actualNullAreaPartitionDivergence w φ (X z)) = _
  rw [hDom]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hA] with z hz
  exact congrArg (fun w : ℝ => chartVolumeDensity G z*w)
    (H.actualNullAreaPartitionDivergence_affine hw hφ p z₀ z L (hReg hz))

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaPartitionDivergence_affine_integral
