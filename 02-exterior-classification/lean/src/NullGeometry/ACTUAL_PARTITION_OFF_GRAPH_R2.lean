import TOD6_ACTUAL_COMPACT_DIVERGENCE_ZERO_R2
import TOD6_ACTUAL_PARTITION_AFFINE_INTEGRAL
import TOD6_ACTUAL_CUTOFF_FIELD
import TOD6_WAVE_CHART_LINEAR
import TOD6_SET_INTEGRAL_LOCALIZE

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actualNullAreaPartitionDivergence_integral_zero_one_chart
    {w φ : M → ℝ} (hw : ContMDiff STModel 𝓘(ℝ) ∞ w) (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ)
    (hK : HasCompactSupport w) (p : M)
    (hSrc : tsupport w ⊆ (extChartAt STModel p).source) {P : Set M} (hP : MeasurableSet P)
    (hSupp : tsupport w ⊆ P) :
    (∫ q in P, H.actualNullAreaPartitionDivergence w φ q ∂H.actualLorentzVolume) = 0 := by
  classical
  let e := extChartAt STModel p
  let L := ContinuousLinearEquiv.refl ℝ SpaceTimeModel
  let F : SpaceTimeModel → SpaceTimeModel := fun y => 0+L y
  let X := e.symm ∘ F
  let G := nullFluxBoxMetric (coordTensor H.g p) 0 L
  let O := F ⁻¹' e.target
  let C := (L.toHomeomorph.trans (Homeomorph.addLeft (0 : SpaceTimeModel))).symm '' (e '' tsupport w)
  let U := fun y => w (X y) • chartGradient G (φ ∘ X) y
  let V := O.indicator U
  have hF (z : SpaceTimeModel) : F z = z := zero_add z
  have hO : MeasurableSet O := (isOpen_extChartAt_target p).measurableSet.preimage
    ((continuous_const.add L.continuous).measurable)
  have hI := nullArea_setIntegral_support_congr H.actualLorentzVolume hP
    (isOpen_extChartAt_source p).measurableSet (H.actualNullAreaPartitionDivergence w φ)
    H.actualNullAreaPartitionDivergence_support (fun q h => iff_of_true (hSupp h) (hSrc h))
  have hEq : X '' O = e.source := by
    ext q
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact e.map_target hy
    · intro hq
      refine ⟨e q,?_,?_⟩
      · change F (e q) ∈ e.target
        rw [hF]
        exact e.map_source hq
      · change e.symm (F (e q)) = q
        rw [hF,e.left_inv hq]
  have hi : (∫ x in X '' O, H.actualNullAreaPartitionDivergence w φ x ∂H.actualLorentzVolume) =
      ∫ z in O, chartVolumeDensity G z * chartVectorDivergence G U z :=
    H.actualNullAreaPartitionDivergence_affine_integral hw hφ p 0 L hO (Subset.refl _)
  rw [hI,← hEq,hi]
  obtain ⟨hC,hCO,hVS,hVd,hGerm⟩ := nullArea_actual_affine_cutoffField H.g H.g_smooth H.lorentz
    hw hφ hK p 0 L hSrc
  have hzEq : (∫ z in O, chartVolumeDensity G z * chartVectorDivergence G U z) =
      ∫ z in O, chartVolumeDensity G z * chartVectorDivergence G V z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hO] with z hz
    exact congrArg (fun x => chartVolumeDensity G z*x)
      (nullArea_chartDivergence_congr_germ G (hGerm z hz)).symm
  rw [hzEq]
  have hDsup : support (fun z => chartVolumeDensity G z * chartVectorDivergence G V z) ⊆ C := by
    intro z hz
    by_contra hn
    have h0 : V =ᶠ[𝓝 z] (0 : SpaceTimeModel → SpaceTimeModel) := by
      filter_upwards [hC.isClosed.isOpen_compl.eventually_mem hn] with y hy
      by_contra h
      exact hy (hVS h)
    apply hz
    change chartVolumeDensity G z * chartVectorDivergence G V z = 0
    rw [nullArea_chartVectorDivergence_zero_of_field_nhds (G:=G) h0,mul_zero]
  have hInt := nullArea_setIntegral_support_congr volume hO MeasurableSet.univ
    (fun z => chartVolumeDensity G z * chartVectorDivergence G V z) hDsup
    (fun z hz => iff_of_true (hCO hz) (mem_univ _))
  rw [hInt,setIntegral_univ]
  exact nullArea_physical_compact_divergence_integral_zero H.g H.g_smooth H.lorentz p 0 L
    hC hCO hVS hVd

theorem actualNullAreaPartitionDivergence_zero_outside
    {w φ : M → ℝ} {P : Set M} (hP : Disjoint (tsupport w) P) :
    (∫ q in P, H.actualNullAreaPartitionDivergence w φ q ∂H.actualLorentzVolume) = 0 := by
  have h : ∀ q ∈ P, H.actualNullAreaPartitionDivergence w φ q = 0 := by
    intro q hq
    by_contra hn
    exact disjoint_left.mp hP (H.actualNullAreaPartitionDivergence_support hn) hq
  exact setIntegral_eq_zero_of_forall_eq_zero h

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaPartitionDivergence_integral_zero_one_chart
#print axioms EMClassification.ClassificationInput.actualNullAreaPartitionDivergence_zero_outside
