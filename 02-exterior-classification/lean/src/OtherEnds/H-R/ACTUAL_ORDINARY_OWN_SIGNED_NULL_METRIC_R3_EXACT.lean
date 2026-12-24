import TOD6_HORIZON_ACTUAL_ORDINARY_OWN_SMOOTH_SIGNED_BOUNDARY_R5_EXACT
import TOD6_HORIZON_ACTUAL_CORNER_OLD_GRAPH_NONZERO_PERP_R2
import TOD6_HORIZON_ACTUAL_CORNER_SAME_REWRITTEN_HEIGHT_CONORMAL_NULL_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- The existing ordinary signed defining function is itself the metric
lowering of the actual null vector. No new signed-height witness is
chosen after fixing the original graph and its side. -/
theorem ClassificationInput.ActualHorizonGraphBox.ordinary_own_signed_boundary_exact_height_and_same_nonzero_null
    {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}
    (D : H.ActualHorizonGraphBox p V) (hD : D.OriginalSmoothPhysicalHorizon) :
    let z := extChartAt STModel p p
    let G := coordTensor H.g p
    let L := (fluxBoxFrame 1 (by norm_num)).trans D.L
    ∃ f : SpaceTimeModel → ℝ, ∃ k : SpaceTimeModel,
      (∀ q, f q = D.b (L.symm (q-z)).2-(L.symm (q-z)).1) ∧ f z = 0 ∧ ContDiffAt ℝ ∞ f z ∧ k ≠ 0 ∧ chartB G z k k = 0 ∧
      fderiv ℝ f z = -originalCornerAmbientConormal L (fderiv ℝ D.b 0) ∧
      (∀ u, fderiv ℝ f z u = -chartB G z u k) ∧
      (∀ᶠ q in 𝓝 p, q ∈ H.outside ↔ 0 < f (extChartAt STModel p q)) := by
  intro z G L
  obtain ⟨f,hExact,hf,hfC,hDf,hSign⟩ := D.actual_ordinary_own_smooth_horizon_signed_boundary_with_exact_height hD
  obtain ⟨r,hr,hb,hGraph⟩ := hD
  let G₀ := nullFluxBoxMetric G z D.L
  let k₀ := chartGradient G₀ (horizonActualGraphDefining D.b) 0
  let k := D.L k₀
  have hx0 : fluxBoxFrame 1 (by norm_num) (D.b 0, (0:SpaceModel)) = 0 := by
    rw [D.center,←Prod.zero_eq_mk,map_zero]
  have hz : z ∈ (extChartAt STModel p).target :=
    (extChartAt STModel p).map_source (mem_extChartAt_source p)
  have hδ := nullArea_affineMetric_det_negative G z 0 D.L
    (actualWritten_lorentz_det_negative H.g H.lorentz p (by simpa only [map_zero,add_zero] using hz))
  have hU : IsUnit (G₀ 0).det := isUnit_iff_ne_zero.mpr hδ.ne
  have hb0 := (hb.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableAt (by simp)
  have hK := horizon_corner_old_graph_gradient_nonzero_perp G₀ D.b 0 hb0
  simp only [hx0] at hK
  have hK₀ : k₀ ≠ 0 := (hK hU).1
  have hNull := (hGraph 0 (mem_ball_self hr)).1
  change chartB G₀ _ _ _ = 0 at hNull
  simp only [hx0] at hNull
  have hIso (a b : SpaceTimeModel) : chartB G z (D.L a) (D.L b) = chartB G₀ 0 a b := by
    rw [nullFluxBoxMetric_bilinear,map_zero,add_zero]
  refine ⟨f,k,hExact,hf,hfC,fun h => hK₀ (D.L.injective (h.trans D.L.map_zero.symm)),?_,hDf,?_,hSign⟩
  · rw [show k = D.L k₀ from rfl,hIso]
    exact hNull
  · intro u
    obtain ⟨w,rfl⟩ := D.L.surjective u
    rw [hDf]
    change -(originalCornerAmbientConormal ((fluxBoxFrame 1 (by norm_num)).trans D.L)
      (fderiv ℝ D.b 0) (D.L w)) = -chartB G z (D.L w) (D.L k₀)
    rw [hIso,show chartB G₀ 0 w k₀ = fderiv ℝ (horizonActualGraphDefining D.b) 0 w
      from chartGradient_pair G₀ _ _ _ hU]
    have hD₀ := (horizon_actual_graph_defining_fderiv D.b 0 hb0).2.fderiv
    rw [hx0] at hD₀
    rw [hD₀]
    change _ = -(w 0 - fderiv ℝ D.b 0 (nullAreaGraphProjection w))
    congr 1
    let E := fluxBoxFrame 1 (by norm_num)
    obtain ⟨⟨t,y⟩,rfl⟩ := E.surjective w
    obtain ⟨h₁,h₂⟩ := nullArea_fluxBoxFrame_one_coords t y
    rw [h₁,h₂]
    change originalCornerCommonBoxConormal (fderiv ℝ D.b 0)
      (((E.trans D.L).symm) ((E.trans D.L) (t,y))) = t-fderiv ℝ D.b 0 y
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl

end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.ordinary_own_signed_boundary_exact_height_and_same_nonzero_null
