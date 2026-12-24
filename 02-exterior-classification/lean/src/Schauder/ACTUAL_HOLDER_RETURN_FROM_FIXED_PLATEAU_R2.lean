import TOD4_SCHAUDER_ACTUAL_HOLDER_AFFINE_RETURN_R4
import TOD4_SCHAUDER_ACTUAL_FIXED_AFFINE_PLATEAU_GERMS
import TOD4_SCHAUDER_ACTUAL_CUTOFF_WEAK_HESSIAN

/-! A single original open ball lies in the pulled-back normalized
plateau. Its original Hessian is Hölder by the real inverse affine
map, with no derivatives of the cutoff on that whole ball. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

set_option maxHeartbeats 750000 in
theorem actualGraph_Holder_original_cutoff_plateau_small_ball
    (z : SpaceModel) (E : SpaceModel≃L[ℝ]SpaceModel) (u η : SpaceModel→ℝ)
    (α C : ℝ) (hα : 0≤α) (hC : 0≤C)
    (s : η=ᶠ[𝓝 (0:SpaceModel)] (fun _=>(1:ℝ)))
    (hw : ContDiff ℝ 2 (actualGraphWeakCutValue η (u∘actualGraphSchauderAffine z E)))
    (hW : actualNewtonHolderMatrixBound α C
      (graphCoreHessian (actualGraphWeakCutValue η (u∘actualGraphSchauderAffine z E)))) :
    ∃ ρ>0,∃ C'≥0,ContDiffOn ℝ 2 u (ball z ρ) ∧
      ∀ i j,ActualGraphLocalScalarHolderBound (ball z ρ) α C' (fun x=>graphCoreHessian u x i j) := by
  let a := actualGraphSchauderAffine z E
  let W := actualGraphWeakCutValue η (u∘a)
  obtain ⟨ρ,ρ₀,ηR⟩ := actualGraph_cutoff_all_inverse_points_in_one_plateau z E η s
  have G (x : SpaceModel) (hx : x∈ball z ρ) :
      W=ᶠ[𝓝 (E.symm (x-z))] u∘a :=
    (ηR x hx).mono (fun y hy=>by
      change η y*u (a y)=u (a y)
      rw [hy,one_mul])
  let M := ‖E.symm.toContinuousLinearMap‖
  have PM (i j : Ix3) : |(E.symm (endUnitAxis j)) i|≤M := by
    have axis : ‖endUnitAxis j‖=1 := by
      rw [endUnitAxis_basis]
      exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one j
    have h := (E.symm.toContinuousLinearMap).le_opNorm (endUnitAxis j)
    rw [axis,mul_one] at h
    have h₂ : |(E.symm (endUnitAxis j)) i|≤‖E.symm (endUnitAxis j)‖ := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (E.symm (endUnitAxis j)) i)
    exact h₂.trans h
  obtain ⟨R,H⟩ := actualGraph_Holder_classical_Hessian_return_same (ball z ρ) z E u W
    hw α C M hα hC (norm_nonneg _) hW PM G
  let C' := 9*M^2*C*(1+‖E.symm.toContinuousLinearMap‖^α)
  have C'₀ : 0≤C' := by dsimp only [C']; positivity
  exact ⟨ρ,ρ₀,C',C'₀,fun x hx=>(R x hx).contDiffWithinAt,H⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_Holder_original_cutoff_plateau_small_ball
