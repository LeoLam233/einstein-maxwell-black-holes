import integration_tod3.SpinActualNativeDiracSameCube
import TOD4_GRAPH_ACTUAL_FILLING_TRUE_CUBE_FINITE_RANK

/-! The same unweighted chart derivative enters the actual
finite-cube mesh. The linear coordinate split preserves volume,
and each restricted derivative energy is bounded by the original
full written energy without changing any physical representative. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinCompactness
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

theorem actualFilling_written_cube_gradient_same_axis
    (u : SpaceModel→ℝ) (C : ContDiff ℝ ∞ u) (i : Ix3) (x : SpaceModel) :
    chartDirectional (cubeCoordinate i) (u ∘ actualSpaceCubeCL.symm) (actualSpaceCubeCL x)=
      chartDirectional (endUnitAxis i) u x := by
  let L := actualSpaceCubeCL
  have H : HasFDerivAt u (fderiv ℝ u x) (L.symm (L x)) := by
    simpa only [L.symm_apply_apply] using (C.differentiable (by simp) x).hasFDerivAt
  have P := H.comp (L x) L.symm.hasFDerivAt
  change (fderiv ℝ (u ∘ L.symm) (L x)) (cubeCoordinate i)=(fderiv ℝ u x) (endUnitAxis i)
  rw [P.fderiv,ContinuousLinearMap.comp_apply,←actual_native_axis_maps_to_spin_axis]
  change (fderiv ℝ u x) (L.symm (L (endUnitAxis i)))=_
  rw [L.symm_apply_apply]

theorem actualFilling_written_cube_smooth_compact_localized
    (u : SpaceModel→ℝ) (C : ContDiff ℝ ∞ u) (K : HasCompactSupport u) :
    ContDiff ℝ ∞ (u ∘ actualSpaceCubeCL.symm) ∧
      HasCompactSupport (u ∘ actualSpaceCubeCL.symm) := by
  let L := actualSpaceCubeCL
  let T := L '' tsupport u
  have Tc : IsCompact T := K.image L.continuous
  refine ⟨C.comp L.symm.contDiff,Tc.of_isClosed_subset (isClosed_tsupport _) ?_⟩
  apply closure_minimal _ Tc.isClosed
  intro y hy
  refine ⟨L.symm y,subset_tsupport _ ?_,L.apply_symm_apply y⟩
  simpa only [Function.mem_support,Function.comp_apply] using hy

theorem actualFilling_real_cube_axis_integral_same_written_price
    (u : SpaceModel→ℝ) (C : ContDiff ℝ ∞ u) (K : HasCompactSupport u)
    (S : Set CubePoint) (i : Ix3) :
    (∫ y in S,(chartDirectional (cubeCoordinate i) (u ∘ actualSpaceCubeCL.symm) y)^2
      ∂cubeLebesgue) ≤ ∫ x,(chartDirectional (endUnitAxis i) u x)^2 := by
  let L := actualSpaceCubeCL
  let w := u ∘ L.symm
  let g := chartDirectional (cubeCoordinate i) w
  obtain ⟨c,k⟩ := actualFilling_written_cube_smooth_compact_localized u C K
  have Gc : Continuous g := (c.fderiv_right (m:=0) (by simp)).continuous.clm_apply continuous_const
  have Gk : HasCompactSupport g := k.fderiv_apply ℝ (cubeCoordinate i)
  have G₂ : HasCompactSupport (fun y=>g y ^ 2) := by
    have E : (fun y=>g y ^ 2)=g*g := by funext y; exact pow_two (g y)
    rw [E]
    exact Gk.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left
  have I : Integrable (fun y=>g y ^ 2) cubeLebesgue :=
    (Gc.pow 2).integrable_of_hasCompactSupport G₂
  refine (setIntegral_le_integral I (Eventually.of_forall (fun _=>sq_nonneg _))).trans_eq ?_
  rw [←actual_spaceCubeEquiv_preserves_volume.integral_comp' (fun y=>g y ^ 2)]
  apply integral_congr_ae
  refine Eventually.of_forall (fun x=>?_)
  change (g (actualSpaceCubeEquiv x))^2=_
  rw [actual_spaceCubeEquiv_sameCL]
  change (chartDirectional (cubeCoordinate i) (u ∘ L.symm) (L x)) ^ 2=_
  rw [actualFilling_written_cube_gradient_same_axis u C i x]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_written_cube_gradient_same_axis
#print axioms EMClassification.Tod4.actualFilling_real_cube_axis_integral_same_written_price