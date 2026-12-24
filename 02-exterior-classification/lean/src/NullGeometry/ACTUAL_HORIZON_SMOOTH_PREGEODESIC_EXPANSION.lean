import TOD6_HORIZON_WRITTEN_SMOOTH_GRAPH_GEOMETRY_DATA_R4
import TOD6_HORIZON_ACTUAL_GRAPH_SCREEN_RIGIDITY_R6
import TOD6_HORIZON_SMOOTH_GRAPH_WEAK_TO_CONORMAL_DIVERGENCE
import TOD6_HORIZON_ACTUAL_AFFINE_LORENTZ_FRAME
import TOD6_HORIZON_LIGHT_SCREEN_FROM_WRITTEN_LORENTZ_R3
import TOD6_ACTUAL_HORIZON_AFFINE_RICCI_MAXWELL
import TOD6_HORIZON_ACTUAL_GRAPH_ZERO_EXPANSION_R3
import TOD6_HORIZON_NULL_SHAPE_ACTUAL_IMMERSION_TANGENT

open Set Filter Function MeasureTheory Matrix
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 850000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
structure HorizonSmoothPregeoExpansion (G : Cov2) (b : SpaceModel → ℝ)
    (U : Set SpaceModel) : Prop where
  data : ∀ x ∈ U,
    let X := actualHorizonScreenImmersion b
    let k := actualHorizonScreenNormal G b
    let κ := fun y => fderiv ℝ (fun z => chartB G z (k z) (k z)) y (eAxis 0)/2
    ContDiffAt ℝ (1+1) b x ∧ ContDiffAt ℝ (1+1) k (X x) ∧
      DifferentiableAt ℝ κ (X x) ∧ MetricConnectionAt G (X x) ∧ MetricJetAt G (X x)
  near : ∀ x ∈ U, ∀ᶠ y in 𝓝 (actualHorizonScreenImmersion b x), MetricConnectionAt G y
  units : ∀ x ∈ U, ∀ᶠ y in 𝓝 (actualHorizonScreenImmersion b x), IsUnit (G y).det
  pregeo : ∀ x ∈ U,
    let y := actualHorizonScreenImmersion b x
    let k := actualHorizonScreenNormal G b
    let κ := fun w => fderiv ℝ (fun z => chartB G z (k z) (k z)) w (eAxis 0)/2
    chartCovariantVectorSlot G k y (k y) = κ y • k y
  expansion : ∀ x ∈ U,
    let y := actualHorizonScreenImmersion b x
    let k := actualHorizonScreenNormal G b
    let A := chartCovariantVectorSlot G k y
    ∀ Q₁ Q₂ : SpaceTimeModel, LightScreen (chartB G y) (k y) Q₁ Q₂ →
      chartB G y Q₁ (A Q₁) + chartB G y Q₂ (A Q₂) = 0

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actual_horizon_smooth_graph_pregeo_expansion
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (b : SpaceModel → ℝ) {U : Set SpaceModel} (hU : IsOpen U)
    (hb : ContDiffOn ℝ ∞ b U) :
    let X := fun x : SpaceModel => fluxBoxFrame 1 (by norm_num) (b x,x)
    let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
    let k := chartGradient G (horizonActualGraphDefining b)
    (∀ x ∈ U, z₀+L (X x) ∈ (extChartAt STModel p).target) →
    (∀ x ∈ U, chartB G (X x) (k (X x)) (k (X x)) = 0) →
    (∀ ψ : SpaceModel → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ U →
      (∫ x, ∑ i : Fin 3, ((∑ j : Fin 3, horizonPhysicalGraphA G x i (b x) j*
        fderiv ℝ b x (nullAreaWrittenAxis j))+horizonPhysicalGraphC G x i (b x))*
        fderiv ℝ ψ x (nullAreaWrittenAxis i)) = 0) →
    HorizonSmoothPregeoExpansion G b U := by
  dsimp only
  intro hMap hNull hWeak
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun x : SpaceModel => J (b x,x)
  let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
  let r := horizonActualGraphDefining b
  let k := chartGradient G r
  let Q := fun y => chartB G y (k y) (k y)
  let κ := fun y => fderiv ℝ Q y (eAxis 0)/2
  let A := chartCovariantVectorSlot G k
  let F := fun y : SpaceTimeModel => z₀+L y
  let O := F ⁻¹' (extChartAt STModel p).target
  let O' := O ∩ (nullAreaGraphProjection ⁻¹' U)
  have hF : Continuous F := continuous_const.add L.continuous
  have hO : IsOpen O := (isOpen_extChartAt_target p).preimage hF
  have hO' : IsOpen O' := hO.inter (hU.preimage nullAreaGraphProjection.continuous)
  have hDet (y : SpaceTimeModel) (hy : y ∈ O) : (G y).det < 0 :=
    nullArea_affineMetric_det_negative _ _ _ _ (actualWritten_lorentz_det_negative H.g H.lorentz p hy)
  have hG := horizon_actual_affineMetric_smooth_on_written_domain H.g H.g_smooth p z₀ L
  have hCO (y : SpaceTimeModel) (hy : y ∈ O) := H.actual_horizon_affine_connection_and_jet p z₀ L hy
  have hX' (x : SpaceModel) (hx : x ∈ U) : X x ∈ O' := by
    refine ⟨hMap x hx,?_⟩
    change nullAreaGraphProjection (J (b x,x)) ∈ U
    rw [(nullArea_fluxBoxFrame_one_coords (b x) x).2]
    exact hx
  have hInv (y : SpaceTimeModel) (hy : y ∈ O) : ((G y)⁻¹).transpose = (G y)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    ext i j
    exact nullArea_affineMetric_symm (coordTensor H.g p) z₀ L
      (coordTensor_symm H.g H.lorentz p) y j i
  obtain ⟨hk,hκ,hW⟩ := horizon_written_smooth_graph_geometry_data G b hU hO hb hG hDet hMap
  have hDiv := horizon_actual_conormal_spatial_divergence_from_graph_weak G b hU
    (hb.of_le (by norm_num)) (fun x hx => hInv _ (hMap x hx))
    (fun i => (hW i).of_le (by norm_num)) hWeak
  have hDefs (x : SpaceModel) (hx : x ∈ U) :
      ContDiffAt ℝ (1+1) b x ∧ ContDiffAt ℝ (1+1) k (X x) ∧
      DifferentiableAt ℝ κ (X x) ∧ MetricConnectionAt G (X x) ∧ MetricJetAt G (X x) := by
    exact ⟨((hb x hx).contDiffAt (hU.mem_nhds hx)).of_le (by norm_num),
      ((hk _ (hX' x hx)).contDiffAt (hO'.mem_nhds (hX' x hx))).of_le (by norm_num),
      ((hκ _ (hX' x hx)).contDiffAt (hO'.mem_nhds (hX' x hx))).differentiableAt (by norm_num),
      hCO _ (hMap x hx)⟩
  have hNear (x : SpaceModel) (hx : x ∈ U) : ∀ᶠ y in 𝓝 (X x), MetricConnectionAt G y :=
    (hO.eventually_mem (hMap x hx)).mono (fun y hy => (hCO y hy).1)
  have hUnits (x : SpaceModel) (hx : x ∈ U) : ∀ᶠ y in 𝓝 (X x), IsUnit (G y).det :=
    (hO.eventually_mem (hMap x hx)).mono (fun y hy => isUnit_iff_ne_zero.mpr (hDet y hy).ne)
  have hInc (x : SpaceModel) (hx : x ∈ U) : Function.Injective (chartB G (X x)) :=
    horizon_chartB_injective_of_det G (X x) (hUnits x hx).self_of_nhds
  have hPre (x : SpaceModel) (hx : x ∈ U) : A (X x) (k (X x)) = κ (X x) • k (X x) := by
    obtain ⟨hb₀,hk₀,_,hM,_⟩ := hDefs x hx
    exact horizon_graph_gradient_nullness_gives_pregeodesic G b x hb₀ hM (hInc x hx)
      (hk₀.differentiableAt (by norm_num)) (hUnits x hx)
      ((hNear x hx).mono (fun _ hy => hy.symm))
      ((hU.eventually_mem hx).mono (fun y hy => hNull y hy))
  have hExp (x : SpaceModel) (hx : x ∈ U) (Q₁ Q₂ : SpaceTimeModel)
      (hs : LightScreen (chartB G (X x)) (k (X x)) Q₁ Q₂) :
      chartB G (X x) Q₁ (A (X x) Q₁) + chartB G (X x) Q₂ (A (X x) Q₂) = 0 := by
    obtain ⟨hb₀,hk₀,_,hM,hJet⟩ := hDefs x hx
    have hSym : (G (X x)).transpose = G (X x) := by
      ext i j
      exact nullArea_affineMetric_symm (coordTensor H.g p) z₀ L
        (coordTensor_symm H.g H.lorentz p) _ j i
    exact horizon_graph_physical_zero_expansion_of_zero_spatial_divergence G b hb₀ Q₁ Q₂
      hs hM hJet hSym (hDet _ (hMap x hx)) (hInc x hx) (hk₀.differentiableAt (by norm_num))
      (hUnits x hx) ((hNear x hx).mono (fun _ hy => hy.symm))
      ((hU.eventually_mem hx).mono (fun y hy => hNull y hy)) (hDiv hx)
  exact ⟨hDefs,hNear,hUnits,hPre,hExp⟩
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_smooth_graph_pregeo_expansion