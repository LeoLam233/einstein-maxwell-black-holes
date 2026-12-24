import TOD6_ACTUAL_PARTITION_INTEGRABLE_R2
import NULL_AREA_DIVERGENCE_TEST_PARTITION

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actualNullAreaWave_partition_fields {ι : Type*}
    (s : Finset ι) (w : ι → M → ℝ) {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ)
    (hw : ∀ i ∈ s, ContMDiff STModel 𝓘(ℝ) ∞ (w i))
    (hs : ∀ x ∈ tsupport φ, ∑ i ∈ s, w i x = 1) (x : M) :
    H.actualNullAreaWave φ x = ∑ i ∈ s, H.actualNullAreaPartitionDivergence (w i) φ x := by
  let e := extChartAt STModel x
  let z : SpaceTimeModel := e x
  let L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel := ContinuousLinearEquiv.refl ℝ _
  let F : SpaceTimeModel → SpaceTimeModel := fun y => 0+L y
  let X := e.symm ∘ F
  let G := nullFluxBoxMetric (coordTensor H.g x) 0 L
  let V := chartGradient G (φ ∘ X)
  have hFid (y : SpaceTimeModel) : F y = y := zero_add y
  have hxS : x ∈ e.source := mem_extChartAt_source x
  have hzT : z ∈ e.target := e.map_source hxS
  have hz : F z ∈ e.target := by rwa [hFid]
  have hx : X z = x := by change e.symm (F z) = x; rw [hFid]; exact e.left_inv hxS
  have hOpen : IsOpen e.target := isOpen_extChartAt_target x
  have hg (y : SpaceTimeModel) (hy : y ∈ e.target) (hOff : X y ∉ tsupport φ) :
      V y = 0 := by
    have hc : ContinuousAt X y := by
      have hX : X = e.symm := funext fun q => congrArg e.symm (hFid q)
      rw [hX]
      exact (continuousOn_extChartAt_symm x).continuousAt (hOpen.mem_nhds hy)
    have hφ0 : φ =ᶠ[𝓝 (X y)] (0 : M → ℝ) := notMem_tsupport_iff_eventuallyEq.mp hOff
    have h0 : φ ∘ X =ᶠ[𝓝 y] (0 : SpaceTimeModel → ℝ) := hc.eventually hφ0
    ext i
    change (∑ j, (G y)⁻¹ i j * chartPartial (φ ∘ X) y j) = 0
    have hder : fderiv ℝ (φ ∘ X) y = 0 :=
      ((hasFDerivAt_const (0:ℝ) y).congr_of_eventuallyEq h0).fderiv
    simp only [chartPartial,hder,zero_apply,mul_zero,Finset.sum_const_zero]
  have he : (fun y => ∑ i ∈ s, w i (X y) • V y) =ᶠ[𝓝 z] V := by
    filter_upwards [hOpen.eventually_mem hzT] with y hy
    rw [← Finset.sum_smul]
    by_cases hφy : X y ∈ tsupport φ
    · rw [hs _ hφy,one_smul]
    · rw [hg _ hy hφy,smul_zero]
  have hV : DifferentiableAt ℝ V z :=
    (nullArea_actual_affineGradient_contDiffAt H.g H.g_smooth H.lorentz hφ x 0 z L hz).differentiableAt
      (by decide)
  have hD (i : ι) (hi : i ∈ s) : DifferentiableAt ℝ (fun y => w i (X y) • V y) z := by
    have hh : ContDiffAt ℝ (1+1) (w i ∘ e.symm) (F z) :=
      nullArea_actualTestWrite_smooth (hw i hi) x hz
    have hF : ContDiffAt ℝ (1+1) F z := contDiffAt_const.add L.contDiff.contDiffAt
    exact ((hh.comp z hF).differentiableAt (by decide)).smul hV
  have hRead := H.actualNullAreaWave_affine hφ x 0 z L hz
  change H.actualNullAreaWave φ (X z) = chartVectorDivergence G V z at hRead
  rw [hx] at hRead
  rw [hRead,← nullArea_chartDivergence_congr_germ G he,nullArea_chartDivergence_finset G s _ hD]
  apply Finset.sum_congr rfl
  intro i hi
  have hr := H.actualNullAreaPartitionDivergence_affine (hw i hi) hφ x 0 z L hz
  change H.actualNullAreaPartitionDivergence (w i) φ (X z) =
    chartVectorDivergence G (fun y => w i (X y) • V y) z at hr
  rw [hx] at hr
  exact hr.symm

variable [MeasurableSpace M] [BorelSpace M]

theorem actualNullAreaDistribution_partition_fields {ι : Type*}
    (s : Finset ι) (w : ι → M → ℝ) {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ)
    (hw : ∀ i ∈ s, ContMDiff STModel 𝓘(ℝ) ∞ (w i) ∧ HasCompactSupport (w i))
    (hs : ∀ x ∈ tsupport φ, ∑ i ∈ s, w i x = 1) (P : Set M) :
    (∫ x in P, H.actualNullAreaWave φ x ∂H.actualLorentzVolume) =
      ∑ i ∈ s, ∫ x in P, H.actualNullAreaPartitionDivergence (w i) φ x ∂H.actualLorentzVolume := by
  simp_rw [H.actualNullAreaWave_partition_fields s w hφ (fun i hi => (hw i hi).1) hs]
  exact integral_finsetSum s (fun i hi =>
    (H.actualNullAreaPartitionDivergence_integrable (hw i hi).1 hφ (hw i hi).2).integrableOn)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaWave_partition_fields
#print axioms EMClassification.ClassificationInput.actualNullAreaDistribution_partition_fields
