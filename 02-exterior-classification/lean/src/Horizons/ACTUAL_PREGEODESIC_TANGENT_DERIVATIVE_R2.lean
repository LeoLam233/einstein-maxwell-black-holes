import TOD4_RAYCHAUDHURI_SAME_NORMAL_R4

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_pregeodesic_acceleration_tangent_slot
    (G : Cov2) (k : SpaceTimeModel → SpaceTimeModel) {x w : SpaceTimeModel}
    (M : MetricConnectionAt G x) (near : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y)
    (hk : ContDiffAt ℝ (1+1) k x)
    (c : ℝ → SpaceTimeModel) (hc₀ : c 0 = x) (hc : HasDerivAt c w 0)
    (κ : ℝ → ℝ) (hκ : DifferentiableAt ℝ κ 0) :
    let A := chartCovariantVectorSlot G k
    let acc := fun y => A y (k y)
    chartB G x w (k x) = 0 →
    (acc ∘ c =ᶠ[𝓝 0] fun t => κ t • k (c t)) →
    chartB G x w (chartCovariantVectorSlot G acc x w) =
      κ 0 * chartB G x w (A x w) := by
  dsimp only
  intro hOrth hAcc
  let A := chartCovariantVectorSlot G k
  let acc := fun y => A y (k y)
  have hkd := hk.differentiableAt (by norm_num)
  have hA := Tod4.chartCovariantVectorSlot_differentiable G k x M near hk
  have hd : DifferentiableAt ℝ acc x := hA.clm_apply hkd
  have hComp := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc₀.symm
  have hK := hkd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc₀.symm
  have hProd := hκ.hasDerivAt.smul hK
  have hRaw := hComp.unique (hProd.congr_of_eventuallyEq hAcc)
  have hAcc₀ : acc x = κ 0 • k x := by
    have hh := hAcc.self_of_nhds
    simpa only [Function.comp_apply,hc₀] using hh
  have hRead : fderiv ℝ acc x w = deriv κ 0 • k x + κ 0 • fderiv ℝ k x w := by
    simpa only [Function.comp_apply,hc₀,add_comm] using hRaw
  change chartB G x w (fderiv ℝ acc x w+chartGamma G x w (acc x)) = _
  rw [hRead,hAcc₀]
  change chartB G x w _ = _ * chartB G x w (fderiv ℝ k x w + chartGamma G x w (k x))
  simp only [map_smul,map_add,smul_eq_mul,hOrth,mul_zero,zero_add]
  ring

end
end EMClassification
#print axioms EMClassification.horizon_pregeodesic_acceleration_tangent_slot
