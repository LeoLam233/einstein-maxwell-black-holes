import GEODESIC_ACTUAL_CONNECTION_DIFFERENTIAL

open Filter Function
open scoped Topology ContDiff
namespace EMClassification

/-- Differentiate the temporal tangent in the sphere-label direction and
commute the two derivatives of the same C2 spatial beam. The minus sign
is the conversion from past beam time to future phase velocity. -/
theorem reverse_beam_mixed {X : ℝ × ℝ → SpaceTimeModel} {V : ℝ → SpaceTimeModel}
    {s : ℝ} {v : SpaceTimeModel}
    (hX : ContDiffAt ℝ (1+1) X (s,0))
    (hV : HasDerivAt V v 0)
    (hPast : ∀ᶠ u in 𝓝 (0:ℝ), fderiv ℝ X (s,u) (1,0) = -V u) :
    HasDerivAt (fun t => fderiv ℝ X (t,0) (0,1)) (-v) s := by
  let T : ℝ × ℝ := (1,0)
  let U : ℝ × ℝ := (0,1)
  have hy : HasDerivAt (fun y : ℝ => (s,y)) U 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' 0)
  have ht : HasDerivAt (fun t : ℝ => (t,0)) T s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const _ _)
  have hD := (hX.fderiv_right_succ.differentiableAt (by decide)).hasFDerivAt
  have a := (hD.comp_hasDerivAt_of_eq 0 hy rfl).clm_apply (hasDerivAt_const 0 T)
  have b := (hD.comp_hasDerivAt_of_eq s ht rfl).clm_apply (hasDerivAt_const s U)
  have aa : HasDerivAt (fun y => fderiv ℝ X (s,y) T)
      (fderiv ℝ (fderiv ℝ X) (s,0) U T) 0 := by
    simpa only [comp_apply,zero_add,map_zero,add_zero] using a
  have bb : HasDerivAt (fun t => fderiv ℝ X (t,0) U)
      (fderiv ℝ (fderiv ℝ X) (s,0) T U) s := by
    simpa only [comp_apply,zero_add,map_zero,add_zero] using b
  have he := aa.unique (hV.neg.congr_of_eventuallyEq hPast)
  rw [hX.isSymmSndFDerivAt (by simp; decide) T U,he] at bb
  exact bb

end EMClassification
#print axioms EMClassification.reverse_beam_mixed

