import TOD6_HORIZON_ACTUAL_GRAPH_WEIGHTED_TRANSVERSE_DIVERGENCE_R4
import TOD6_HORIZON_GRAPH_NORMSQUARE_VERTICAL_DERIVATIVE_R2
import TOD6_HORIZON_ACTUAL_GRAPH_NULL_PREGEODESIC_R3
import TOD6_HORIZON_PREGEODESIC_TRACE_SCREEN_R2
import NULL_AREA_DIVERGENCE_TRACE_R2

open Set Filter Function
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

set_option maxHeartbeats 475000 in
theorem horizon_graph_physical_zero_expansion_of_zero_spatial_divergence
    (G : Cov2) (b : SpaceModel → ℝ) {x : SpaceModel}
    (hb : ContDiffAt ℝ (1+1) b x) :
    let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
    let y₀ := X x
    let r := horizonActualGraphDefining b
    let k := chartGradient G r
    let Q := fun y => chartB G y (k y) (k y)
    let ρ := chartVolumeDensity G
    let B := chartB G y₀
    ∀ U V : SpaceTimeModel,
    LightScreen B (k y₀) U V →
    MetricConnectionAt G y₀ → MetricJetAt G y₀ →
    (G y₀).transpose = G y₀ → (G y₀).det < 0 →
    Function.Injective B → DifferentiableAt ℝ k y₀ →
    (∀ᶠ y in 𝓝 y₀, IsUnit (G y).det) →
    (∀ᶠ y in 𝓝 y₀, ∀ a b, chartB G y a b = chartB G y b a) → ((Q ∘ X) =ᶠ[𝓝 x] 0) →
    (∑ i : Fin 3, fderiv ℝ (fun y => ρ (X y)*k (X y) i.succ) x (nullAreaWrittenAxis i)) = 0 →
    B U (chartCovariantVectorSlot G k y₀ U) + B V (chartCovariantVectorSlot G k y₀ V) = 0 := by
  dsimp only
  intro U V hScreen hConn hG hSym hDet hInj hk hUnits hSymNear hNull hDiv
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun y : SpaceModel => J (b y,y)
  let y₀ := X x
  let r := horizonActualGraphDefining b
  let k := chartGradient G r
  let Q := fun y => chartB G y (k y) (k y)
  let ρ := chartVolumeDensity G
  let B := chartB G y₀
  let A := chartCovariantVectorSlot G k y₀
  let κ := fderiv ℝ Q y₀ (eAxis 0)/2
  have hbD := hb.differentiableAt (by norm_num)
  have hρ := chartVolume_differentiable G y₀ hG hDet
  have hρpos : 0 < ρ y₀ := Real.sqrt_pos.mpr (abs_pos.mpr hDet.ne)
  have hQ : DifferentiableAt ℝ Q y₀ :=
    ((hConn.B.differentiableAt (by norm_num)).clm_apply hk).clm_apply hk
  have hNull₀ : Q y₀ = 0 := hNull.self_of_nhds
  have hGrad₀ := chartGradient_pair G r y₀ (k y₀) (isUnit_iff_ne_zero.mpr hDet.ne)
  have hK₀ : fderiv ℝ r y₀ (k y₀) = 0 := hGrad₀.symm.trans hNull₀
  have hZ : HasFDerivAt (fun y => ρ y • k y)
      ((ρ y₀) • fderiv ℝ k y₀ + (fderiv ℝ ρ y₀).smulRight (k y₀)) y₀ := by
    change HasFDerivAt (ρ • k) _ y₀
    exact hρ.hasFDerivAt.smul hk.hasFDerivAt
  have hT := horizon_graph_weighted_divergence_transverse G b ρ k hbD hZ.differentiableAt
  have hVert := horizon_graph_normSquare_vertical_derivative G b hbD hk hQ hUnits
  have hRead : fderiv ℝ r y₀ (fderiv ℝ (fun y => ρ y • k y) y₀ (eAxis 0)) =
      ρ y₀ * fderiv ℝ Q y₀ (eAxis 0) := by
    rw [hZ.fderiv,add_apply,smul_apply,
      ContinuousLinearMap.smulRight_apply,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      hK₀,mul_zero,add_zero,hVert]
  rw [hDiv,sub_zero,hRead,chartVolume_weighted_actual G k y₀ hG hSym hDet
    (fun i => (axisRead i).differentiableAt.comp y₀ hk)] at hT
  have hD : chartVectorDivergence G k y₀ = fderiv ℝ Q y₀ (eAxis 0) :=
    mul_left_cancel₀ hρpos.ne' hT
  have hTrace : chartVectorDivergence G k y₀ = axisTrace A.toLinearMap := by
    rw [chartVectorDivergence_isTrace G k y₀ hk]
    unfold Matrix.trace axisTrace
    exact Finset.sum_congr rfl (fun i _ => fluxTransferMatrix_apply A i i)
  have hAk : A.toLinearMap (k y₀) = κ • k y₀ :=
    horizon_graph_gradient_nullness_gives_pregeodesic G b x hb hConn hInj hk hUnits hSymNear hNull
  have hR : ContDiffAt ℝ (1+1) r y₀ := by
    have hπ := (nullArea_fluxBoxFrame_one_coords (b x) x).2
    have hC : ContDiffAt ℝ (1+1) b (nullAreaGraphProjection y₀) := hπ.symm ▸ hb
    exact (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0).contDiff.contDiffAt.sub
      (hC.comp y₀ nullAreaGraphProjection.contDiff.contDiffAt)
  have hGd : ∀ᶠ y in 𝓝 y₀, ∀ w, chartB G y (k y) w = fderiv ℝ r y w :=
    (hUnits.and hSymNear).mono (fun y hy w => (hy.2 _ _).trans (chartGradient_pair G r y w hy.1))
  have hSelf : ∀ v w, B (A.toLinearMap v) w = B (A.toLinearMap w) v :=
    fun v w => chartGradient_covariant_symmetric hConn hR hk hGd v w
  have hN : B (k y₀) (eAxis 0) = 1 :=
    (hConn.symm _ _).trans ((chartGradient_pair G r y₀ _ (isUnit_iff_ne_zero.mpr hDet.ne)).trans
      (horizon_graph_gradient_defining_vertical_unit b x hbD))
  have h := horizon_pregeodesic_trace_screen B (k y₀) U V hScreen hConn.symm hNull₀
    (show B (k y₀) (eAxis 0) ≠ 0 from hN.trans_ne one_ne_zero) A.toLinearMap κ hAk hSelf
  rw [← hTrace,hD] at h
  change B U (A U) + B V (A V) = 0
  dsimp [κ] at h
  linarith only [h]

end
end EMClassification
#print axioms EMClassification.horizon_graph_physical_zero_expansion_of_zero_spatial_divergence
