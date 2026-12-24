import TOD6_CHART_PARTITION_POLARIZATION_R2
import TOD6_ACTUAL_AFFINE_GRADIENT_SMOOTH
import TOD6_ACTUAL_AFFINE_WAVE

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The globally defined divergence of the physical cutoff gradient.
The affine readback below identifies exactly the original field. -/
def actualNullAreaPartitionDivergence (w φ : M → ℝ) (x : M) : ℝ :=
  (H.actualNullAreaWave (fun y => w y*φ y) x +
    w x * H.actualNullAreaWave φ x - φ x * H.actualNullAreaWave w x) / 2

theorem actualNullAreaPartitionDivergence_affine {w φ : M → ℝ}
    (hw : ContMDiff STModel 𝓘(ℝ) ∞ w) (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ)
    (p : M) (z₀ z : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hz : z₀+L z ∈ (extChartAt STModel p).target) :
    let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
    let X := (extChartAt STModel p).symm ∘ (fun y => z₀+L y)
    H.actualNullAreaPartitionDivergence w φ (X z) =
      chartVectorDivergence G (fun y => w (X y) • chartGradient G (φ ∘ X) y) z := by
  let F := fun y : SpaceTimeModel => z₀+L y
  let X := (extChartAt STModel p).symm ∘ F
  let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
  have hF : ContDiff ℝ (1+1) F := contDiff_const.add L.contDiff
  have hNear : ∀ᶠ y in 𝓝 z, F y ∈ (extChartAt STModel p).target :=
    hF.continuous.continuousAt.eventually ((isOpen_extChartAt_target p).eventually_mem hz)
  have ht {u : M → ℝ} (hu : ContMDiff STModel 𝓘(ℝ) ∞ u)
      {y : SpaceTimeModel} (hy : F y ∈ (extChartAt STModel p).target) :
      DifferentiableAt ℝ (u ∘ X) y := by
    have hs : ContDiffAt ℝ (1+1) (u ∘ (extChartAt STModel p).symm) (F y) :=
      nullArea_actualTestWrite_smooth hu p hy
    exact (hs.comp y hF.contDiffAt).differentiableAt (by decide)
  have hg {u : M → ℝ} (hu : ContMDiff STModel 𝓘(ℝ) ∞ u) :
      DifferentiableAt ℝ (chartGradient G (u ∘ X)) z :=
    (nullArea_actual_affineGradient_contDiffAt H.g H.g_smooth H.lorentz hu p z₀ z L hz).differentiableAt
      (by decide)
  have hdet : IsUnit (G z).det := isUnit_iff_ne_zero.mpr
    (nullArea_affineMetric_det_negative (coordTensor H.g p) z₀ z L
      (actualWritten_lorentz_det_negative H.g H.lorentz p hz)).ne
  have hSymG : ∀ y i j, G y i j = G y j i :=
    nullArea_affineMetric_symm (coordTensor H.g p) z₀ L (coordTensor_symm H.g H.lorentz p)
  have hSym (u v : SpaceTimeModel) : chartB G z u v = chartB G z v u := by
    rw [chartB_eval,chartB_eval,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hSymG z i j]
    ring
  have hp := nullArea_chartPartition_divergence_polarization G (ht hφ hz) (ht hw hz)
    (hNear.mono fun _ hy => ⟨ht hφ hy,ht hw hy⟩) (hg hφ) (hg hw) hdet hSym
  change H.actualNullAreaPartitionDivergence w φ (X z) = _
  unfold actualNullAreaPartitionDivergence
  have hWP : H.actualNullAreaWave (fun y => w y * φ y) (X z) =
      nullAreaChartWave G (fun y => w (X y) * φ (X y)) z :=
    H.actualNullAreaWave_affine (φ:=fun y => w y * φ y) (hw.mul hφ) p z₀ z L hz
  have hWF : H.actualNullAreaWave φ (X z) = nullAreaChartWave G (φ ∘ X) z :=
    H.actualNullAreaWave_affine hφ p z₀ z L hz
  have hWW : H.actualNullAreaWave w (X z) = nullAreaChartWave G (w ∘ X) z :=
    H.actualNullAreaWave_affine hw p z₀ z L hz
  rw [hWP,hWF,hWW]
  exact hp.symm

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaPartitionDivergence_affine
