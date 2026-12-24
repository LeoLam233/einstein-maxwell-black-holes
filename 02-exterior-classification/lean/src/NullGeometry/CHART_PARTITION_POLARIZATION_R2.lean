import TOD6_WAVE_CHART_LINEAR

open Set Filter Function
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

theorem nullArea_chartGradient_mul (G : Cov2) {f w : SpaceTimeModel → ℝ}
    {x : SpaceTimeModel} (hf : DifferentiableAt ℝ f x)
    (hw : DifferentiableAt ℝ w x) :
    chartGradient G (fun y => w y * f y) x =
      w x • chartGradient G f x + f x • chartGradient G w x := by
  ext i
  change (∑ j, (G x)⁻¹ i j * chartPartial (fun y => w y * f y) x j) =
    w x * (∑ j, (G x)⁻¹ i j * chartPartial f x j) +
    f x * (∑ j, (G x)⁻¹ i j * chartPartial w x j)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hd : chartPartial (fun y => w y * f y) x j =
      w x * chartPartial f x j + f x * chartPartial w x j := by
    change fderiv ℝ (w*f) x (eAxis j) = _
    rw [(hw.hasFDerivAt.mul hf.hasFDerivAt).fderiv]
    rfl
  rw [hd]
  ring

theorem nullArea_chartDivergence_smul (G : Cov2)
    {w : SpaceTimeModel → ℝ} {V : SpaceTimeModel → SpaceTimeModel}
    {x : SpaceTimeModel} (hw : DifferentiableAt ℝ w x) (hV : DifferentiableAt ℝ V x) :
    chartVectorDivergence G (fun y => w y • V y) x =
      w x * chartVectorDivergence G V x + fderiv ℝ w x (V x) := by
  have hP (i : Ix4) : chartPartial (fun y => (w y • V y) i) x i =
      w x * chartPartial (fun y => V y i) x i + V x i * chartPartial w x i := by
    have hi : DifferentiableAt ℝ (fun y => V y i) x := (axisRead i).differentiableAt.comp x hV
    change fderiv ℝ (w * fun y => V y i) x (eAxis i) = _
    rw [(hw.hasFDerivAt.mul hi.hasFDerivAt).fderiv]
    rfl
  have hR : fderiv ℝ w x (V x) = ∑ i, V x i * chartPartial w x i := by
    conv_lhs => rw [← sum_smul_eAxis (V x)]
    simp only [map_sum,map_smul,smul_eq_mul,chartPartial]
  unfold chartVectorDivergence
  rw [hR,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hP,mul_add,Finset.mul_sum]
  have he : (∑ j, christoffel G x i i j * (w x • V x) j) =
      ∑ j, w x * (christoffel G x i i j * V x j) := by
    apply Finset.sum_congr rfl
    intro j _
    change _ * (w x * V x j) = _
    ring
  rw [he]
  ring

/-- Polarization of the physical wave represents the divergence of
the field w • grad f, without assigning any chart-dependent meaning. -/
theorem nullArea_chartPartition_divergence_polarization (G : Cov2)
    {w f : SpaceTimeModel → ℝ} {x : SpaceTimeModel}
    (hf : DifferentiableAt ℝ f x) (hw : DifferentiableAt ℝ w x)
    (hNear : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ w y)
    (hdf : DifferentiableAt ℝ (chartGradient G f) x)
    (hdw : DifferentiableAt ℝ (chartGradient G w) x)
    (hDet : IsUnit (G x).det)
    (hSym : ∀ u v, chartB G x u v = chartB G x v u) :
    chartVectorDivergence G (fun y => w y • chartGradient G f y) x =
      (nullAreaChartWave G (fun y => w y*f y) x +
       w x * nullAreaChartWave G f x - f x * nullAreaChartWave G w x) / 2 := by
  have hGradient : chartGradient G (fun y => w y*f y) =ᶠ[𝓝 x]
      (fun y => w y • chartGradient G f y + f y • chartGradient G w y) :=
    hNear.mono fun _ h => nullArea_chartGradient_mul G h.1 h.2
  have hCross : fderiv ℝ w x (chartGradient G f x) =
      fderiv ℝ f x (chartGradient G w x) := by
    rw [← chartGradient_pair G w x _ hDet,← chartGradient_pair G f x _ hDet]
    exact hSym _ _
  unfold nullAreaChartWave
  rw [nullArea_chartDivergence_congr_germ G hGradient]
  have hdf' : DifferentiableAt ℝ (fun y => w y • chartGradient G f y) x := hw.smul hdf
  have hdw' : DifferentiableAt ℝ (fun y => f y • chartGradient G w y) x := hf.smul hdw
  rw [nullArea_chartDivergence_add G hdf' hdw',
    nullArea_chartDivergence_smul G hw hdf, nullArea_chartDivergence_smul G hf hdw,hCross]
  ring

end
end EMClassification
#print axioms EMClassification.nullArea_chartGradient_mul
#print axioms EMClassification.nullArea_chartDivergence_smul
#print axioms EMClassification.nullArea_chartPartition_divergence_polarization
