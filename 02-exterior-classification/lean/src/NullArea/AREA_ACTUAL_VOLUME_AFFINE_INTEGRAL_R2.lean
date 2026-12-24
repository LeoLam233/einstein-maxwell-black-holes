import NULL_AREA_ACTUAL_VOLUME_GLOBAL
import NULL_AREA_ACTUAL_VOLUME_INTEGRAL
import NULL_AREA_ACTUAL_BOX_METRIC
import NULL_AREA_AREA_FORMULA_R3

open Set Filter Function MeasureTheory
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- Exact signed integration in the genuine affine graph box:
the outer affine Jacobian is absorbed by the pulled-back physical
metric's own volume density. -/
theorem ClassificationInput.actualLorentzVolume_affine_chart_integral
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (z₀ : SpaceTimeModel)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) {A : Set M}
    (hA : MeasurableSet A) (hp : A ⊆ (extChartAt STModel p).source)
    (w : M → ℝ) (hw : Measurable w) :
    let e := extChartAt STModel p
    let F := fun z : SpaceTimeModel => z₀+L z
    let U := F ⁻¹' (e '' A)
    let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
    (∫ y in A, w y ∂H.actualLorentzVolume) =
      ∫ z in U, chartVolumeDensity G z * w (e.symm (F z)) := by
  let e := extChartAt STModel p
  let F := fun z : SpaceTimeModel => z₀+L z
  let U := F ⁻¹' (e '' A)
  let ρ := chartVolumeDensity (coordTensor H.g p)
  have hI : MeasurableSet (e '' A) :=
    nullArea_regular_image_borel (nullAreaRealExtOpenChart p) hA hp
  have hF : Continuous F := continuous_const.add L.continuous
  have hU : MeasurableSet U := hI.preimage hF.measurable
  have hi : Injective F := fun x y h => L.injective (add_left_cancel h)
  have hs : Surjective F := by
    intro y
    use L.symm (y-z₀)
    change z₀ + L (L.symm (y-z₀)) = y
    rw [L.apply_symm_apply]
    abel
  have him : F '' U = e '' A := image_preimage_eq _ hs
  have he := H.actualLorentzVolume_chart_integral H.actualLorentzVolume H.actualLorentzVolume_read
    p hA hp w hw
  have hder (z : SpaceTimeModel) (hz : z ∈ U) :
      HasFDerivWithinAt F L.toContinuousLinearMap U z :=
    ((L.toContinuousLinearMap.hasFDerivAt).const_add z₀).hasFDerivWithinAt
  have ha := (rayFlux_chart_area_change volume hU hder hi.injOn (fun z => ρ z * w (e.symm z))).2
  rw [him] at ha
  change _ = ∫ z in U, chartVolumeDensity (nullFluxBoxMetric (coordTensor H.g p) z₀ L) z * w (e.symm (F z))
  rw [he,ha]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  change |L.toContinuousLinearMap.det| * (ρ (F z) * w (e.symm (F z))) =
    chartVolumeDensity (nullFluxBoxMetric (coordTensor H.g p) z₀ L) z * w (e.symm (F z))
  rw [nullFluxBoxMetric_volume,mul_assoc]


end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualLorentzVolume_affine_chart_integral
