import TOD4_S1_ACTUAL_EXISTING_ROOM_INVERSE_WHOLE_OPEN_SMOOTH_R2

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual forward/return chart maps are already smooth
on native open sets. Their genuine inverse laws on small
neighborhoods imply the return differential is a continuous
linear equivalence, with the other true differential as inverse. -/
theorem actualS1_two_smooth_true_return_maps_have_inverse_frechet_jets
    (F G : E→E) (x : E)
    (Fdiff : DifferentiableAt ℝ F x) (Gdiff : DifferentiableAt ℝ G (F x))
    (val : G (F x)=x) (GF : G∘F=ᶠ[𝓝 x] id) (FG : F∘G=ᶠ[𝓝 (F x)] id) :
    ∃ J : E≃L[ℝ]E, HasFDerivAt F J.toContinuousLinearMap x ∧
      J.symm.toContinuousLinearMap=fderiv ℝ G (F x) := by
  let A := fderiv ℝ F x
  let B := fderiv ℝ G (F x)
  have P : HasFDerivAt F A x := Fdiff.hasFDerivAt
  have Q : HasFDerivAt G B (F x) := Gdiff.hasFDerivAt
  have QF : B.comp A=ContinuousLinearMap.id ℝ E :=
    ((Q.comp x P).congr_of_eventuallyEq GF.symm).unique (hasFDerivAt_id x)
  have P' : HasFDerivAt F A (G (F x)) := by rw [val]; exact P
  have PF : A.comp B=ContinuousLinearMap.id ℝ E :=
    ((P'.comp (F x) Q).congr_of_eventuallyEq FG.symm).unique (hasFDerivAt_id (F x))
  have jin : Function.Injective A := by
    intro u v T
    calc
      u=B (A u) := (congrArg (fun A : E→L[ℝ]E=>A u) QF).symm
      _=B (A v) := congrArg (fun w=>B w) T
      _=v := congrArg (fun A : E→L[ℝ]E=>A v) QF
  have jsur : Function.Surjective A :=
    fun v=>⟨B v,congrArg (fun A : E→L[ℝ]E=>A v) PF⟩
  let J := (LinearEquiv.ofBijective A.toLinearMap ⟨jin,jsur⟩).toContinuousLinearEquiv
  refine ⟨J,P,?_⟩
  ext y
  have E : J (B y)=y := congrArg (fun A : E→L[ℝ]E=>A y) PF
  exact J.injective ((J.apply_symm_apply y).trans E.symm)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_two_smooth_true_return_maps_have_inverse_frechet_jets
