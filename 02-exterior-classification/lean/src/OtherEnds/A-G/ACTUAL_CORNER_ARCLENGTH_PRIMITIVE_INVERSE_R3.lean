import TOD6_OTHER_END_ACTUAL_ORIGINAL_AXIS_ROOT_SLOPE_R3
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- A strictly positive real arclength density gives a real local
inverse of the actual primitive. The inverse graph is not a
separately chosen parametrization and has the exact reciprocal jet. -/
theorem other_end_actual_corner_arclength_primitive_has_true_inverse
    (F : ℝ → ℝ) (t v : ℝ) (hF : ContDiffAt ℝ ∞ F t)
    (hD : HasDerivAt F v t) (hv : 0 < v) :
    ∃ b : ℝ → ℝ, b (F t) = t ∧ ContDiffAt ℝ ∞ b (F t) ∧
      (∀ᶠ s in 𝓝 (F t), F (b s) = s) ∧ fderiv ℝ b (F t) 1 = v⁻¹ := by
  let D := fun z : ℝ × ℝ => F z.2-z.1
  let B : (ℝ × ℝ) →L[ℝ] ℝ := v • ContinuousLinearMap.snd ℝ ℝ ℝ -
    ContinuousLinearMap.fst ℝ ℝ ℝ
  have hC : ContDiffAt ℝ ∞ D (F t,t) := (hF.comp _ contDiff_snd.contDiffAt).sub
    contDiff_fst.contDiffAt
  have hB : HasFDerivAt D B (F t,t) := by
    have hd := hD.hasFDerivAt.comp (F t,t) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hMap : (ContinuousLinearMap.toSpanSingleton ℝ v).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) =
        v • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      apply DFunLike.ext
      intro z
      exact mul_comm z.2 v
    rw [hMap] at hd
    exact hd.sub (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h0 : D (F t,t) = 0 := sub_self _
  have hAxis : fderiv ℝ D (F t,t) (0,1) = v := by
    rw [hB.fderiv]
    simp [B]
  obtain ⟨b,h0b,hCb,hZero,hSlope⟩ :=
    other_end_actual_original_axis_root_has_same_slope D (F t) t h0 hC (hAxis.symm ▸ hv)
  refine ⟨b,h0b,hCb,hZero.mono (fun s hs => sub_eq_zero.mp hs),?_⟩
  rw [hSlope,hAxis,hB.fderiv]
  simp [B,one_div]

end
end EMClassification
#print axioms EMClassification.other_end_actual_corner_arclength_primitive_has_true_inverse