import TOD6_ACTUAL_HORIZON_UPPER_SURFACE_ZERO_SECOND_R4
import TOD6_HORIZON_AFFINE_BOX_COMPRESSED_SCREEN
import TOD6_HORIZON_CONORMAL_SIGN_LOCAL
import TOD6_HORIZON_SCREEN_CLM_INJECTIVE
import GEODESIC_ACTUAL_CHART_CONE_R2

open Set Filter Function
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The genuine affine-box vertical cannot be orthogonal to the
nonzero physical null generator. Continuity fixes the sign in the
same affine box on a neighborhood. -/
theorem actual_horizon_affine_conormal_sign
    (p : M) {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hO : O ⊆ (extChartAt STModel p).target)
    (hz : z ∈ O) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hT : chartB (coordTensor H.g p) z (L (eAxis 0)) (L (eAxis 0)) < 0)
    (T K U V : SpaceTimeModel) (h : HorizonScreenGram (chartB (coordTensor H.g p) z) T K U V) :
    let P := horizonScreenParameterCLM K U V
    let W := fun y => A.exp (z,P y)
    let W' := fun y => L.symm (W y-z)
    let G' := nullFluxBoxMetric (coordTensor H.g p) z L
    let q := (EuclideanSpace.basisFun (Fin 3) ℝ) 0
    let κ := fun y => chartB G' (W' y) (eAxis 0) (fderiv ℝ W' y q)
    κ 0 ≠ 0 ∧ (∀ᶠ y in 𝓝 0, κ y ≠ 0 ∧ |κ y|/κ y = |κ 0|/κ 0) := by
  dsimp only
  let G := coordTensor H.g p
  let P := horizonScreenParameterCLM K U V
  let W := fun y => A.exp (z,P y)
  let W' := fun y => L.symm (W y-z)
  let G' := nullFluxBoxMetric G z L
  let q := (EuclideanSpace.basisFun (Fin 3) ℝ) 0
  let κ := fun y => chartB G' (W' y) (eAxis 0) (fderiv ℝ W' y q)
  let k := fun y => chartB G (W y) (L (eAxis 0)) (fderiv ℝ W y q)
  obtain ⟨hW0,hWc,hD⟩ := horizon_true_exp_immersion_at_center A P
  change W 0 = z at hW0
  have hPq : P q = K := by
    dsimp [P,q]
    rw [horizonScreenParameterCLM_read]
    simp
  have hK : K ≠ 0 := by
    intro hk
    have hh := h.2.2.2.2.2.2
    rw [hk,map_zero] at hh
    norm_num at hh
  have hCone := actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous
    H.timelike_direction p hO
  have hPair : chartB G z (L (eAxis 0)) K ≠ 0 := by
    rw [chartB_symm H.g H.lorentz p z]
    exact hCone.pair_ne_zero hz hK h.1.le hT
  have hk0 : k 0 ≠ 0 := by
    change chartB G (W 0) (L (eAxis 0)) (fderiv ℝ W 0 q) ≠ 0
    have h₀ : W 0 = z := hW0
    rw [h₀,hD.fderiv,hPq]
    exact hPair
  have hZ : W 0 ∈ (extChartAt STModel p).target := by rw [hW0]; exact hO hz
  have hB : ContinuousAt (fun y => chartB G (W y)) 0 :=
    (actualMetricJetAt H.g H.g_smooth p _ hZ).chartB_diff.continuousAt.comp hWc.continuousAt
  have hkC : ContinuousAt k 0 :=
    (hB.clm_apply continuousAt_const).clm_apply (hWc.fderiv_right_succ.continuousAt.clm_apply continuousAt_const)
  have hEq (y : SpaceModel) (hy : DifferentiableAt ℝ W y) : κ y = k y := by
    have hD' : HasFDerivAt W' (L.symm.toContinuousLinearMap.comp (fderiv ℝ W y)) y :=
      L.symm.toContinuousLinearMap.hasFDerivAt.comp y (hy.hasFDerivAt.sub_const z)
    have hBack : z+L (W' y)=W y := by
      change z+L (L.symm (W y-z)) = W y
      rw [L.apply_symm_apply]
      abel
    change chartB G' (W' y) (eAxis 0) (fderiv ℝ W' y q) = k y
    rw [hD'.fderiv,nullFluxBoxMetric_bilinear,hBack]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,L.apply_symm_apply,k]
  have hD₀ : (z,P 0) ∈ A.domain := by simpa only [map_zero] using A.domain_mem
  have hNear : ∀ᶠ y in 𝓝 (0 : SpaceModel), (z,P y) ∈ A.domain :=
    (continuous_const.prodMk P.continuous).continuousAt.tendsto.eventually (A.domain_open.mem_nhds hD₀)
  have hSame : κ =ᶠ[𝓝 (0 : SpaceModel)] k := hNear.mono (fun y hy => hEq y
    ((horizon_true_exp_parameter_c2 A P hy).differentiableAt (by decide)))
  have hκ0 : κ 0 ≠ 0 := hSame.self_of_nhds.symm ▸ hk0
  have hκC : ContinuousAt κ 0 := hkC.congr_of_eventuallyEq hSame
  refine ⟨hκ0,?_⟩
  have hNot : ∀ᶠ y in 𝓝 0, κ y ≠ 0 :=
    hκC.tendsto.eventually (isClosed_singleton.isOpen_compl.mem_nhds hκ0)
  exact hNot.and (horizon_conormal_sign_locally_constant hκC hκ0)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_affine_conormal_sign