import TOD6_OTHER_END_ACTUAL_AXIS_HIT_C2
import TOD6_OTHER_END_HIT_TIME_TRUE_SCREEN_GRAM_R4
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Same original written null ray, with a genuine transverse local
defining function for the initial cut. The hitting map is the
original affine-parameter flow evaluated at one implicit time. -/
theorem other_end_actual_transverse_ray_hit_has_C2_time
    (F : ℝ × E → V) (ρ : V → ℝ) (t : ℝ) (x : E)
    (hF : ContDiffAt ℝ (1+1) F (t,x)) (hρ : ContDiffAt ℝ (1+1) ρ (F (t,x)))
    (hz : ρ (F (t,x)) = 0)
    (hCross : fderiv ℝ ρ (F (t,x)) (fderiv ℝ F (t,x) (1,0)) ≠ 0) :
    ∃ s : E → ℝ, s x = t ∧ ContDiffAt ℝ (1+1) s x ∧
      (∀ᶠ y in 𝓝 x, ρ (F (s y,y)) = 0) ∧
      ContDiffAt ℝ (1+1) (fun y => F (s y,y)) x := by
  let R : (E × ℝ) ≃L[ℝ] (ℝ × E) := ContinuousLinearEquiv.prodComm ℝ E ℝ
  let d := fun y : E × ℝ => ρ (F (R y))
  have hd : ContDiffAt ℝ (1+1) d (x,t) :=
    hρ.comp (x,t) (hF.comp (x,t) R.contDiff.contDiffAt)
  have hD : fderiv ℝ d (x,t) (0,1) =
      fderiv ℝ ρ (F (t,x)) (fderiv ℝ F (t,x) (1,0)) := by
    have hFR := (hF.differentiableAt (by simp)).hasFDerivAt.comp (x,t) R.hasFDerivAt
    have hFull := (hρ.differentiableAt (by simp)).hasFDerivAt.comp (x,t) hFR
    change fderiv ℝ (ρ ∘ F ∘ R) (x,t) (0,1) = _
    rw [hFull.fderiv]
    rfl
  have hZ : d (x,t) = 0 := hz
  obtain ⟨s,hs,hS,hHit⟩ := WedgeEdge.other_end_actual_axis_hit_is_C2
    d x t hZ hd (hD.symm ▸ hCross)
  refine ⟨s,hs,hS,hHit,?_⟩
  have hPair : ContDiffAt ℝ (1+1) (fun y => (s y,y)) x := hS.prodMk contDiffAt_id
  have hFx : ContDiffAt ℝ (1+1) F (s x,x) := by rwa [hs]
  exact ContDiffAt.comp x (f := fun y : E => (s y,y)) hFx hPair

end
end EMClassification
#print axioms EMClassification.other_end_actual_transverse_ray_hit_has_C2_time