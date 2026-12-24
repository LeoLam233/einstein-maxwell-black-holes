import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
import RAY_ACTUAL_PHASE_JET_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The two-slot chain rule used for true horizon recharting and
reparameterization, with the same local first-order Fréchet maps. -/
theorem horizon_actual_full_hessian_comp_chain
    (a : F → G) (b : E → F) (x u v : E)
    (ha : ContDiffAt ℝ (1+1) a (b x)) (hb : ContDiffAt ℝ (1+1) b x)
    (hChain : ∀ᶠ y in 𝓝 x, fderiv ℝ (a ∘ b) y =
      (fderiv ℝ a (b y)).comp (fderiv ℝ b y)) :
    fderiv ℝ (fderiv ℝ (a ∘ b)) x u v =
      fderiv ℝ (fderiv ℝ a) (b x) (fderiv ℝ b x u) (fderiv ℝ b x v) +
        fderiv ℝ a (b x) (fderiv ℝ (fderiv ℝ b) x u v) := by
  let q : ℝ → E := fun t => x+t • u
  have hq : HasDerivAt q u 0 := by
    simpa only [q,id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const u).const_add x)
  have hq₀ : q 0 = x := by simp [q]
  have hBq : HasDerivAt (b ∘ q) (fderiv ℝ b x u) 0 :=
    (hb.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hq hq₀.symm
  have hAq : HasDerivAt (fun t => fderiv ℝ a (b (q t)))
      (fderiv ℝ (fderiv ℝ a) (b x) (fderiv ℝ b x u)) 0 :=
    (ha.fderiv_right_succ.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hBq (by simp only [hq₀])
  have hDq : HasDerivAt (fun t => fderiv ℝ b (q t))
      (fderiv ℝ (fderiv ℝ b) x u) 0 :=
    (hb.fderiv_right_succ.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hq hq₀.symm
  have hVq : HasDerivAt (fun t => fderiv ℝ b (q t) v) (fderiv ℝ (fderiv ℝ b) x u v) 0 := by
    simpa only [map_zero,add_zero] using hDq.clm_apply (hasDerivAt_const (0:ℝ) v)
  have hGoalJet := hAq.clm_apply hVq
  simp only [hq₀] at hGoalJet
  have hTotal := ha.comp x hb
  have hCq : HasDerivAt (fun t => fderiv ℝ (a ∘ b) (q t))
      (fderiv ℝ (fderiv ℝ (a ∘ b)) x u) 0 :=
    (hTotal.fderiv_right_succ.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hq hq₀.symm
  have hCJ : HasDerivAt (fun t => fderiv ℝ (a ∘ b) (q t) v)
      (fderiv ℝ (fderiv ℝ (a ∘ b)) x u v) 0 := by
    simpa only [map_zero,add_zero] using hCq.clm_apply (hasDerivAt_const (0:ℝ) v)
  have hloc : Tendsto q (𝓝 0) (𝓝 x) := hq₀ ▸ hq.continuousAt.tendsto
  have hSame : (fun t => fderiv ℝ (a ∘ b) (q t) v) =ᶠ[𝓝 0]
      (fun t => fderiv ℝ a (b (q t)) (fderiv ℝ b (q t) v)) :=
    (hloc.eventually hChain).mono (fun t ht => congrArg (fun L : E →L[ℝ] G => L v) ht)
  exact hCJ.unique (hGoalJet.congr_of_eventuallyEq hSame)

end
end EMClassification
#print axioms EMClassification.horizon_actual_full_hessian_comp_chain
