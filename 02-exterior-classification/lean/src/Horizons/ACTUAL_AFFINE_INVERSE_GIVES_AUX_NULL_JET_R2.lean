import TOD6_HORIZON_ACTUAL_AFFINE_AUX_CORRECTION_SCALE_R2
import TOD6_HORIZON_ACTUAL_NORMALIZED_NULL_PHASE_ALL_CHARTS

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Exact normalized state equation of the same physical affine
null arc under its inverse positive auxiliary arclength clock. -/
theorem horizon_actual_affine_inverse_gives_auxiliary_null_jet
    (G : Cov2) (A : SpaceTimeModel → ChartBilinear)
    (x v : ℝ → SpaceTimeModel) (ρ : ℝ → ℝ) (t : ℝ)
    (hA : DifferentiableAt ℝ A (x (ρ t)))
    (hSym : ∀ u w, A (x (ρ t)) u w = A (x (ρ t)) w u)
    (hPos : 0 < A (x (ρ t)) (v (ρ t)) (v (ρ t)))
    (hρ : HasDerivAt ρ (Real.sqrt (A (x (ρ t)) (v (ρ t)) (v (ρ t))))⁻¹ t)
    (hx : HasDerivAt x (v (ρ t)) (ρ t))
    (hv : HasDerivAt v (-chartGamma G (x (ρ t)) (v (ρ t)) (v (ρ t))) (ρ t)) :
    let a := fun s => Real.sqrt (A (x s) (v s) (v s))
    let F : ℝ → GeodesicState := fun s => (x (ρ s),(a (ρ s))⁻¹ • v (ρ s))
    HasDerivAt F (horizonNullNormalizedField G A (F t)) t ∧
      A (F t).1 (F t).2 (F t).2 = 1 := by
  dsimp only
  let a := fun s => Real.sqrt (A (x s) (v s) (v s))
  let X := x ∘ ρ
  let W := fun s => (a (ρ s))⁻¹ • v (ρ s)
  let d := (fderiv ℝ A (X t) (v (ρ t)) (v (ρ t)) (v (ρ t)) -
    2*A (X t) (chartGamma G (X t) (v (ρ t)) (v (ρ t))) (v (ρ t))) / (2*a (ρ t))
  have hD : HasDerivAt a d (ρ t) := horizon_actual_affine_aux_speed_derivative G A x v (ρ t) hA hSym hPos hx hv
  have ha : 0 < a (ρ t) := Real.sqrt_pos.mpr hPos
  obtain ⟨hX,hW⟩ := horizon_actual_affine_to_auxiliary_reparametrization_jet G x v a ρ t d ha hρ hD hx hv
  have hCorr : horizonNullAuxiliarySpeedCorrection G A (X t) (W t) = -d/(a (ρ t))^2 :=
    horizon_actual_affine_auxiliary_correction_matches G A (X t) (v (ρ t)) hPos
  refine ⟨?_,?_⟩
  · change HasDerivAt (fun s => (X s,W s)) (W t,
      horizonNullAuxiliarySpeedCorrection G A (X t) (W t) • W t -
      chartGamma G (X t) (W t) (W t)) t
    rw [hCorr]
    exact hX.prodMk hW
  · change A (X t) (W t) (W t) = 1
    simp only [W,map_smul,smul_apply,smul_eq_mul]
    have hSq : a (ρ t) ^ 2 = A (X t) (v (ρ t)) (v (ρ t)) := Real.sq_sqrt hPos.le
    rw [← hSq]
    field_simp

end
end EMClassification
#print axioms EMClassification.horizon_actual_affine_inverse_gives_auxiliary_null_jet
