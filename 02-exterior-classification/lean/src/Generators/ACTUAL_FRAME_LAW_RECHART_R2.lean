import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_AUTONOMOUS_FIELD_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_TRANSPORT_RECHART_JET_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Radical covariant derivative and preservation of the same
covector constraint determine the screen-frame evolution law. -/
theorem horizon_actual_frame_law_from_radical_and_constraint
    (G : Cov2) (lam : SpaceTimeModel → SpaceTimeModel →L[ℝ] ℝ)
    (x E : ℝ → SpaceTimeModel) (t c : ℝ) (v d : SpaceTimeModel)
    (hlam : DifferentiableAt ℝ lam (x t)) (hOne : lam (x t) v = 1)
    (hx : HasDerivAt x v t) (hE : HasDerivAt E d t)
    (hRad : d + chartGamma G (x t) v (E t) = c • v)
    (hZero : HasDerivAt (fun r => lam (x r) (E r)) 0 t) :
    d + chartGamma G (x t) v (E t) =
      -(horizonGeneratorCovectorDerivative G lam (x t) v (E t)) • v := by
  have hL := HasFDerivAt.comp_hasDerivAt (l := lam) (f := x) t hlam.hasFDerivAt hx
  have h0 := (hL.clm_apply hE).unique hZero
  change (fderiv ℝ lam (x t) v) (E t) + lam (x t) d = 0 at h0
  have hS := congrArg (fun u => lam (x t) u) hRad
  simp only [map_add,map_smul,smul_eq_mul,hOne,mul_one] at hS
  have hc : c = -(horizonGeneratorCovectorDerivative G lam (x t) v (E t)) := by
    unfold horizonGeneratorCovectorDerivative
    linarith only [hS,h0]
  rwa [hc] at hRad

/-- The actual frame ODE is chart-independent. The proof uses the
same scalar constraint germ and the physical Levi-Civita transition,
not a separately chosen orthogonal connection for the screen. -/
theorem horizon_actual_frame_law_rechart
    (G G' : Cov2)
    (lam lam' : SpaceTimeModel → SpaceTimeModel →L[ℝ] ℝ)
    (F : SpaceTimeModel → SpaceTimeModel)
    (x E : ℝ → SpaceTimeModel) (t : ℝ) (v d : SpaceTimeModel)
    (hF : ContDiffAt ℝ (1+1) F (x t))
    (hC : ConnectionMap G G' F (x t))
    (hG : MetricConnectionAt G (x t)) (hG' : MetricConnectionAt G' (F (x t)))
    (hAux : DifferentiableAt ℝ lam (x t)) (hAux' : DifferentiableAt ℝ lam' (F (x t)))
    (hx : HasDerivAt x v t) (hE : HasDerivAt E d t)
    (hOne : lam (x t) v = 1)
    (hOne' : lam' (F (x t)) (fderiv ℝ F (x t) v) = 1)
    (hFrame : d + chartGamma G (x t) v (E t) =
      -(horizonGeneratorCovectorDerivative G lam (x t) v (E t)) • v)
    (hLam : (fun s => lam' (F (x s)) (fderiv ℝ F (x s) (E s))) =ᶠ[𝓝 t]
      (fun s => lam (x s) (E s))) :
    let y := F ∘ x
    let E' := fun s => fderiv ℝ F (x s) (E s)
    let v' := fderiv ℝ F (x t) v
    ∃ d', HasDerivAt E' d' t ∧ d' + chartGamma G' (y t) v' (E' t) =
      -(horizonGeneratorCovectorDerivative G' lam' (y t) v' (E' t)) • v' := by
  dsimp only
  let y := F ∘ x
  let W := fun s => fderiv ℝ F (x s) (E s)
  let v' := fderiv ℝ F (x t) v
  let c := -(horizonGeneratorCovectorDerivative G lam (x t) v (E t))
  obtain ⟨d',hD,hCov⟩ :=
    horizon_generator_covariant_vector_rechart_jet G G' hF hC hG hG' hx hE
  have hRad : d' + chartGamma G' (y t) v' (W t) = c • v' := by
    rw [hFrame,map_smul] at hCov
    exact hCov
  have hy : HasDerivAt y v' t :=
    (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hx
  have hZ := horizon_generator_frame_covector_constraint_derivative G x (fun _ => v) E lam t
    hx hE.differentiableAt hAux hOne (by rw [hE.deriv]; exact hFrame)
  exact ⟨d',hD,horizon_actual_frame_law_from_radical_and_constraint G' lam' y W t c v' d'
    hAux' hOne' hy hD hRad (hZ.congr_of_eventuallyEq hLam)⟩

end
end EMClassification
#print axioms EMClassification.horizon_actual_frame_law_from_radical_and_constraint
#print axioms EMClassification.horizon_actual_frame_law_rechart
