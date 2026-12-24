import TOD6_HORIZON_ACTUAL_CORNER_NORMALIZED_PHYS_CHART_ISOMETRY_R5
import TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_NULL_FROM_SAME_REWRITTEN_GRAPH_R2
import TOD6_HORIZON_ACTUAL_CORNER_OLD_GRAPH_NONZERO_PERP_R2
import TOD6_HORIZON_ACTUAL_SAME_REWRITTEN_HEIGHT_TOTALLY_GEODESIC_R6

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

set_option maxHeartbeats 1600000 in
/-- The same physical change of chart identifies the ordinary horizon's
null normal with the null covector of the rewritten original height. -/
theorem ClassificationInput.ActualHorizonGraphBox.actual_same_rewritten_height_conormal_null
    {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}
    (D : H.ActualHorizonGraphBox p V) (hD : D.OriginalSmoothPhysicalHorizon)
    (q : M) (hq : p ∈ (extChartAt STModel q).source)
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (b : SpaceModel → ℝ) (x : SpaceModel)
    (hb : DifferentiableAt ℝ b x)
    (hGraph : ∀ᶠ y in 𝓝 (x,b x),
      (extChartAt STModel q).symm (extChartAt STModel q p+L ((y.2,y.1)-(b x,x))) ∈ H.HplusClosed
        ↔ y.2 = b y.1) :
    let G := coordTensor H.g q
    let z := extChartAt STModel q p
    let k := chartGradient G (normWedgeConormal L b x) z
    chartB G z k k = 0 := by
  dsimp only
  let z := extChartAt STModel p p
  let Z := extChartAt STModel q p
  let R := fun w => D.L.symm (H.rechart q p w-z)
  let G := coordTensor H.g q
  let G₀ := nullFluxBoxMetric (coordTensor H.g p) z D.L
  let X := fun y : SpaceModel => Z+L ((b y,y)-(b x,x))
  let Y := normWedgeGraph (fluxBoxFrame 1 (by norm_num)) D.b
  let k := nullAreaGraphProjection ∘ R ∘ X
  let C : (SpaceModel × ℝ) →L[ℝ] (ℝ × SpaceModel) :=
    (ContinuousLinearMap.snd ℝ SpaceModel ℝ).prod (ContinuousLinearMap.fst ℝ SpaceModel ℝ)
  let L' := L.toContinuousLinearMap.comp C
  have hEq := D.actual_rewritten_horizon_reparameterization q hq L' b x hb.continuousAt hGraph
  have hxZ : X x = Z := by simp only [X,sub_self,map_zero,add_zero]
  have hRp : H.rechart q p Z = z := H.rechart_val hq p
  have hRz : R Z = 0 := by
    change D.L.symm (H.rechart q p Z-z) = 0
    rw [hRp,sub_self,map_zero]
  have hk₀ : k x = 0 := by simp only [k,Function.comp_apply,hxZ,hRz,map_zero]
  have hXform : X = fun y => (Z-L (b x,x))+normWedgeGraph L b y := by
    funext y
    change Z+L ((b y,y)-(b x,x)) = (Z-L (b x,x))+L (b y,y)
    rw [map_sub]
    abel
  have hX' : HasFDerivAt X (fderiv ℝ (normWedgeGraph L b) x) x := by
    rw [hXform]
    exact (L.hasFDerivAt.comp x (hb.hasFDerivAt.prodMk (hasFDerivAt_id x))).differentiableAt.hasFDerivAt.const_add _
  have hR := (H.actual_corner_normalized_phys_chart_connection p q hq D.L).1
  have hR' : DifferentiableAt ℝ R (X x) := by
    rw [hxZ]
    exact hR.differentiableAt (by simp)
  have hK := nullAreaGraphProjection.differentiableAt.comp x (hR'.comp x hX'.differentiableAt)
  obtain ⟨r,hr,hOldB,hOld⟩ := hD
  have hOldD : DifferentiableAt ℝ D.b 0 := ((hOldB 0 (mem_ball_self hr)).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableAt (by simp)
  have hYc : DifferentiableAt ℝ Y (k x) := by
    rw [hk₀]
    exact ((fluxBoxFrame 1 (by norm_num)).hasFDerivAt.comp 0
      (hOldD.hasFDerivAt.prodMk (hasFDerivAt_id 0))).differentiableAt
  have hDY : ∀ u, fderiv ℝ R Z (fderiv ℝ (normWedgeGraph L b) x u) = fderiv ℝ Y 0 (fderiv ℝ k x u) := by
    have hChart := (hR'.hasFDerivAt.comp x hX').fderiv
    have hParam := (hYc.hasFDerivAt.comp x hK.hasFDerivAt).fderiv
    have hGerm : (R ∘ X) =ᶠ[𝓝 x] (Y ∘ k) := hEq
    rw [hGerm.fderiv_eq,hParam,hk₀,hxZ] at hChart
    exact fun u => (congrArg (fun T : SpaceModel →L[ℝ] SpaceTimeModel => T u) hChart).symm
  have hb₀ : D.b 0 = 0 := D.center
  have hY₀ : Y 0 = 0 := by simp [Y,normWedgeGraph,hb₀]
  let kOld := chartGradient G₀ (horizonActualGraphDefining D.b) 0
  have hz : z + D.L (0:SpaceTimeModel) ∈ (extChartAt STModel p).target := by
    rw [map_zero,add_zero]
    exact (extChartAt STModel p).map_source (mem_extChartAt_source p)
  have hd₀ := nullArea_affineMetric_det_negative _ _ _ D.L (actualWritten_lorentz_det_negative H.g H.lorentz p hz)
  have hOldPerp := horizon_corner_old_graph_gradient_nonzero_perp G₀ D.b 0 hOldD
  change IsUnit (G₀ (Y 0)).det →
    chartGradient G₀ (horizonActualGraphDefining D.b) (Y 0) ≠ 0 ∧
    (∀ u, chartB G₀ (Y 0) (fderiv ℝ Y 0 u)
      (chartGradient G₀ (horizonActualGraphDefining D.b) (Y 0)) = 0) at hOldPerp
  rw [hY₀] at hOldPerp
  obtain ⟨hKN,hKP⟩ := hOldPerp (isUnit_iff_ne_zero.mpr hd₀.ne)
  have hNull := (hOld 0 (mem_ball_self hr)).1
  change chartB G₀ (Y 0) (chartGradient G₀ (horizonActualGraphDefining D.b) (Y 0))
    (chartGradient G₀ (horizonActualGraphDefining D.b) (Y 0)) = 0 at hNull
  rw [hY₀] at hNull
  have hDet := isUnit_iff_ne_zero.mpr
    (actualWritten_lorentz_det_negative H.g H.lorentz q ((extChartAt STModel q).map_source hq)).ne
  exact horizon_corner_physical_null_from_same_rewritten_graph G G₀ Z 0 L b x hb (fderiv ℝ R Z)
    (H.actual_corner_normalized_phys_chart_derivative_onto p q hq D.L)
    (H.actual_corner_normalized_phys_chart_isometry p q hq D.L)
    hDet (chartB_symm H.g H.lorentz q Z) kOld hKN hNull (fun u => by rw [hDY]; exact hKP _)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actual_same_rewritten_height_conormal_null
