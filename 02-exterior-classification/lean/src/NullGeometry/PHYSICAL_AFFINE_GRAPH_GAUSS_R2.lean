import TOD6_WEIGHTED_AFFINE_GRAPH_GAUSS
import TOD6_WEIGHTED_GRAPH_DENSITY_READ_R2
import TOD6_ACTUAL_WEIGHTED_COMPONENT_R2
import TOD6_SET_INTEGRAL_LOCALIZE
import NULL_AREA_CHART_TEST_SUPPORT_R3

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

/-- The source local graph flux formula for any genuine vector field
written in an actual Lorentz affine chart and localized in that
chart. The tested field is zero outside its compact support. -/
theorem nullArea_physical_affine_graphGauss
    (g : MetricField M) (hg : SmoothTwoTensor g) (hLor : LorentzSignature g)
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    {b : SpaceModel → ℝ} {K : NNReal} (hb : LipschitzWith K b)
    {b₀ b₁ : ℝ} (hB : ∀ x, b x ∈ Icc b₀ b₁)
    {V : SpaceTimeModel → SpaceTimeModel} {C A : Set SpaceTimeModel}
    (hC : IsCompact C) (hA : MeasurableSet A)
    (hReg : ∀ x ∈ C, z₀+L x ∈ (extChartAt STModel p).target)
    (hSupp : support V ⊆ C)
    (hV : ∀ x, z₀+L x ∈ (extChartAt STModel p).target → ContDiffAt ℝ 1 V x)
    (hSide : ∀ z ∈ C, z ∈ A ↔ z 0 < b (nullAreaGraphProjection z)) :
    let G := nullFluxBoxMetric (coordTensor g p) z₀ L
    let J := fluxBoxFrame 1 (by norm_num)
    let X := fun y => J (b y,y)
    (∫ z in A, chartVolumeDensity G z * chartVectorDivergence G V z) =
      ∫ y, nullAreaGraphFluxDensity b (chartVolumeDensity G ∘ X) (fun y => J.symm (V (X y))) y := by
  let G := nullFluxBoxMetric (coordTensor g p) z₀ L
  let ρ := chartVolumeDensity G
  let W := fun (i : Ix4) (z : SpaceTimeModel) => ρ z * V z i
  let B := {z : SpaceTimeModel | z 0 < b (nullAreaGraphProjection z)}
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun y => J (b y,y)
  have hW (i : Ix4) := nullArea_actual_weightedComponent_compact g hg hLor p z₀ L hC hSupp hReg hV i
  have hOff (z : SpaceTimeModel) (hz : z ∉ C) : V =ᶠ[𝓝 z] (0 : SpaceTimeModel → SpaceTimeModel) := by
    filter_upwards [hC.isClosed.isOpen_compl.eventually_mem hz] with x hx
    by_contra hn
    exact hx (hSupp hn)
  have hWd (z : SpaceTimeModel) (hz : z ∉ C) (i : Ix4) : fderiv ℝ (W i) z = 0 := by
    have he : W i =ᶠ[𝓝 z] (0 : SpaceTimeModel → ℝ) := by
      filter_upwards [hOff z hz] with x hx
      change ρ x * V x i = 0
      rw [show V x = 0 from hx,PiLp.zero_apply,mul_zero]
    exact (hasFDerivAt_const (0:ℝ) z |>.congr_of_eventuallyEq he).fderiv
  have hSupport : support (fun z => ∑ i : Ix4, fderiv ℝ (W i) z (eAxis i)) ⊆ C := by
    intro z hz
    by_contra h
    apply hz
    apply Finset.sum_eq_zero
    intro i _
    rw [hWd z h i,zero_apply]
  have hRead (z : SpaceTimeModel) :
      ρ z * chartVectorDivergence G V z = ∑ i : Ix4, fderiv ℝ (W i) z (eAxis i) := by
    by_cases hz : z ∈ C
    · have hd := actualWritten_lorentz_det_negative g hLor p (hReg z hz)
      have hSym : (coordTensor g p (z₀+L z)).transpose = coordTensor g p (z₀+L z) := by
        ext i j
        exact coordTensor_symm g hLor p _ j i
      have hjet := actualMetricJetAt g hg p _ (hReg z hz)
      have hv := (hV z (hReg z hz)).differentiableAt (by decide)
      exact (nullFluxBox_weighted_divergence (coordTensor g p) z₀ z L V hjet hSym hd
        (fun i => (axisRead i).differentiableAt.comp z hv)).symm
    · have hzero := nullArea_chartVectorDivergence_zero_of_field_nhds (G:=G) (hOff z hz)
      rw [hzero,mul_zero]
      symm
      exact Finset.sum_eq_zero (fun i _ => by rw [hWd z hz i,zero_apply])
  have hBmeas : MeasurableSet B := measurableSet_lt (axisRead 0).continuous.measurable
    (hb.continuous.comp nullAreaGraphProjection.continuous).measurable
  dsimp only
  change (∫ z in A, ρ z * chartVectorDivergence G V z) =
      ∫ y, nullAreaGraphFluxDensity b (ρ ∘ X) (fun y => J.symm (V (X y))) y
  calc
    _ = ∫ z in A, ∑ i : Ix4, fderiv ℝ (W i) z (eAxis i) := by simp_rw [hRead]
    _ = ∫ z in B, ∑ i : Ix4, fderiv ℝ (W i) z (eAxis i) :=
      nullArea_setIntegral_support_congr volume hA hBmeas _ hSupport hSide
    _ = _ := by
      rw [nullArea_weightedAffine_graphGauss hb hB W (fun i => (hW i).1) (fun i => (hW i).2)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (nullArea_weighted_graphDensity_read b ρ V)

end
end EMClassification
#print axioms EMClassification.nullArea_physical_affine_graphGauss
