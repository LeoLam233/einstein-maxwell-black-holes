import HORIZON_GRADIENT_ACCELERATION_R3
import TOD6_HORIZON_ACTUAL_GRAPH_DEFINING_TEST_FLUX_R2
import NULL_AREA_REGULAR_PHYSICAL_COVECTOR_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_graph_gradient_defining_vertical_unit
    (b : SpaceModel → ℝ) (x : SpaceModel) (hb : DifferentiableAt ℝ b x) :
    let X := fluxBoxFrame 1 (by norm_num) (b x,x)
    fderiv ℝ (horizonActualGraphDefining b) X (eAxis 0) = 1 := by
  dsimp only
  rw [(horizon_actual_graph_defining_fderiv b x hb).2.fderiv,sub_apply,
    ContinuousLinearMap.comp_apply,horizon_graphProjection_axes.1,map_zero,sub_zero]
  simp [eAxis,PiLp.proj_apply]

theorem horizon_graph_gradient_nullness_gives_pregeodesic
    (G : Cov2) (b : SpaceModel → ℝ) (x : SpaceModel)
    (hb : ContDiffAt ℝ (1+1) b x) :
    let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
    let y₀ := X x
    let r := horizonActualGraphDefining b
    let k := chartGradient G r
    let Q := fun y => chartB G y (k y) (k y)
    MetricConnectionAt G y₀ →
    Function.Injective (chartB G y₀) →
    DifferentiableAt ℝ k y₀ →
    (∀ᶠ y in 𝓝 y₀, IsUnit (G y).det) →
    (∀ᶠ y in 𝓝 y₀, ∀ a b, chartB G y a b = chartB G y b a) →
    ((Q ∘ X) =ᶠ[𝓝 x] 0) →
    fderiv ℝ k y₀ (k y₀) + chartGamma G y₀ (k y₀) (k y₀) =
      ((fderiv ℝ Q y₀ (eAxis 0))/2) • k y₀ := by
  dsimp only
  intro hM hIn hK hDet hSym hNull
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun y : SpaceModel => J (b y,y)
  let y₀ := X x
  let r := horizonActualGraphDefining b
  let k := chartGradient G r
  let Q := fun y => chartB G y (k y) (k y)
  let db := fderiv ℝ b x
  let D := J.toContinuousLinearMap.comp (db.prod (ContinuousLinearMap.id ℝ SpaceModel))
  have hX : HasFDerivAt X D x :=
    J.hasFDerivAt.comp x ((hb.differentiableAt (by norm_num)).hasFDerivAt.prodMk
      (hasFDerivAt_id x))
  have hQ : DifferentiableAt ℝ Q y₀ :=
    ((hM.B.differentiableAt (by norm_num)).clm_apply hK).clm_apply hK
  have hDQ : (fderiv ℝ Q y₀).comp D = 0 := by
    rw [← (hQ.hasFDerivAt.comp x hX).fderiv,hNull.fderiv_eq]
    exact fderiv_const_apply _
  have hR : ContDiffAt ℝ (1+1) r y₀ := by
    have hπ : nullAreaGraphProjection y₀ = x := (nullArea_fluxBoxFrame_one_coords (b x) x).2
    have hB : ContDiffAt ℝ (1+1) b (nullAreaGraphProjection y₀) := hπ.symm ▸ hb
    exact (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0).contDiff.contDiffAt.sub
      (hB.comp y₀ nullAreaGraphProjection.contDiff.contDiffAt)
  have hGrad : ∀ᶠ y in 𝓝 y₀, ∀ a, chartB G y (k y) a = fderiv ℝ r y a :=
    (hDet.and hSym).mono (fun y hy a => (hy.2 _ _).trans (chartGradient_pair G r y a hy.1))
  have hRder := (horizon_actual_graph_defining_fderiv b x (hb.differentiableAt (by norm_num))).2.fderiv
  have hW (w : SpaceTimeModel) : w =
      (fderiv ℝ r y₀ w) • eAxis 0 + D (nullAreaGraphProjection w) := by
    rw [hRder,sub_apply,ContinuousLinearMap.comp_apply,
      ← nullAreaSpaceTime_vertical_one,← J.map_smul]
    change w = J ((w 0 - db (nullAreaGraphProjection w)) • (1,0)) +
      J (db (nullAreaGraphProjection w),nullAreaGraphProjection w)
    rw [← J.map_add]
    conv_lhs => rw [← nullAreaSpaceTime_vertical_base w]
    apply congrArg J
    ext <;> simp [db]
  apply hIn
  ext w
  have hQw : fderiv ℝ Q y₀ w = fderiv ℝ r y₀ w * fderiv ℝ Q y₀ (eAxis 0) := by
    conv_lhs => rw [hW w]
    have hv := congrArg (fun T : SpaceModel →L[ℝ] ℝ => T (nullAreaGraphProjection w)) hDQ
    change fderiv ℝ Q y₀ (D (nullAreaGraphProjection w)) = 0 at hv
    rw [map_add,map_smul,smul_eq_mul,hv,add_zero]
  have h := chartGradient_covariant_acceleration hM hR hK hGrad w
  rw [hQw] at h
  have hPair := hGrad.self_of_nhds w
  change chartB G y₀ _ w = chartB G y₀ (_ • k y₀) w
  rw [map_smul,smul_apply,smul_eq_mul,hPair]
  linarith only [h]

end
end EMClassification
#print axioms EMClassification.horizon_graph_gradient_defining_vertical_unit
#print axioms EMClassification.horizon_graph_gradient_nullness_gives_pregeodesic
