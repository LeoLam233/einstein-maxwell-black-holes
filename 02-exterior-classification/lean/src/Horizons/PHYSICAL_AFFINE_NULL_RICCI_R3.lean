import TOD6_HORIZON_PHYSICAL_AFFINE_CONNECTION_COVARIANT_R5
import GEODESIC_ACTUAL_RICCI_SCREEN_R2
import TOD2_NORM_ORIGINAL_DUAL_BASIS_TRACE_R2

open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix
namespace EMClassification
noncomputable section

theorem horizon_affine_curvature_of_same_connection_germ
    (G G' : Cov2) (z₀ x : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hΓ : DifferentiableAt ℝ (chartGamma G) (z₀+L x))
    (hΓ' : DifferentiableAt ℝ (chartGamma G') x)
    (hSame : ∀ᶠ y in 𝓝 x, ∀ u v,
      L (chartGamma G' y u v) = chartGamma G (z₀+L y) (L u) (L v))
    (a b c : SpaceTimeModel) :
    L (chartR G' x a b c) = chartR G (z₀+L x) (L a) (L b) (L c) := by
  let F := fun y : SpaceTimeModel => z₀+L y
  have hF : HasFDerivAt F L.toContinuousLinearMap x :=
    L.toContinuousLinearMap.hasFDerivAt.const_add z₀
  have hDG (u v d : SpaceTimeModel) :
      L (fderiv ℝ (chartGamma G') x d u v) =
        fderiv ℝ (chartGamma G) (F x) (L d) (L u) (L v) := by
    have hL₁ := hΓ'.hasFDerivAt.clm_apply (hasFDerivAt_const u x)
    have hL₂ := hL₁.clm_apply (hasFDerivAt_const v x)
    have hL := L.hasFDerivAt.comp x hL₂
    have hR₁ := hΓ.hasFDerivAt.clm_apply (hasFDerivAt_const (L u) (F x))
    have hR₂ := hR₁.clm_apply (hasFDerivAt_const (L v) (F x))
    have hR := hR₂.comp x hF
    have hE : (fun y => L (chartGamma G' y u v)) =ᶠ[𝓝 x]
        (fun y => chartGamma G (F y) (L u) (L v)) := hSame.mono fun y hy => hy u v
    have h := congrArg (fun D : SpaceTimeModel →L[ℝ] SpaceTimeModel => D d)
      (hL.unique (hR.congr_of_eventuallyEq hE))
    simpa [ContinuousLinearMap.flip_apply] using h
  rw [chartR,chartR]
  simp only [map_add,map_sub,hDG,hSame.self_of_nhds,F]

theorem horizon_affine_axisTrace_conjugate
    (A A' : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (h : ∀ v, L (A' v) = A (L v)) : axisTrace A' = axisTrace A := by
  let e := fun i : Ix4 => L (eAxis i)
  let row := fun i : Ix4 => ((axisRead i).comp L.symm.toContinuousLinearMap).toLinearMap
  have hExp (v : SpaceTimeModel) : v = ∑ i : Ix4, row i v • e i := by
    have hX := congrArg L (sum_smul_eAxis (L.symm v))
    change v = ∑ i : Ix4, (L.symm v) i • L (eAxis i)
    simpa only [map_sum,map_smul,L.apply_symm_apply] using hX.symm
  have hT := norm_axis_trace_in_any_expanding_basis A e row hExp
  change axisTrace A = _ at hT
  rw [hT]
  unfold axisTrace
  apply Finset.sum_congr rfl
  intro i _
  change A' (eAxis i) i = axisRead i (L.symm (A (L (eAxis i))))
  rw [← h,L.symm_apply_apply]
  rfl

theorem horizon_affine_null_ricci_conjugate
    (G G' : Cov2) (z₀ x : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hΓ : DifferentiableAt ℝ (chartGamma G) (z₀+L x))
    (hΓ' : DifferentiableAt ℝ (chartGamma G') x)
    (hSame : ∀ᶠ y in 𝓝 x, ∀ u v,
      L (chartGamma G' y u v) = chartGamma G (z₀+L y) (L u) (L v))
    (k : SpaceTimeModel) :
    (fun i => k i) ⬝ᵥ (Matrix.of (ricci G' x) *ᵥ fun j => k j) =
      (fun i => L k i) ⬝ᵥ (Matrix.of (ricci G (z₀+L x)) *ᵥ fun j => L k j) := by
  rw [← chartR_full_trace G' x hΓ' k k,← chartR_full_trace G (z₀+L x) hΓ (L k) (L k)]
  exact horizon_affine_axisTrace_conjugate _ _ L
    (fun v => horizon_affine_curvature_of_same_connection_germ G G' z₀ x L hΓ hΓ' hSame v k k)

end
end EMClassification
#print axioms EMClassification.horizon_affine_curvature_of_same_connection_germ
#print axioms EMClassification.horizon_affine_axisTrace_conjugate
#print axioms EMClassification.horizon_affine_null_ricci_conjugate
