import NULL_AREA_HORIZONTAL_NO_EXTRA
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Horizontal contribution on a true fixed-coordinate slice,
applied to one globally extended smooth weighted component.
There are no endpoint terms because its cutoff is zero on both
faces for every vertical coordinate. -/
theorem nullArea_horizontal_global {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [SFinite μ] {a c l h : ℝ} (hac : a ≤ c)
    {B : Y → ℝ → ℝ} {K : NNReal} (hB : Continuous (fun p : Y × ℝ => B p.1 p.2))
    (hLip : ∀ y, LipschitzWith K (B y)) (hRange : ∀ y x, B y x ∈ Icc l h)
    {W : Y → ℝ × ℝ → ℝ} (hW : ∀ y, ContDiff ℝ 1 (W y))
    (hFace : ∀ y t, W y (a,t) = 0 ∧ W y (c,t) = 0)
    (hI : Integrable (fun p : (Y × ℝ) × ℝ => fderiv ℝ (W p.1.1) (p.1.2,p.2) (1,0))
      ((μ.prod (volume.restrict (Ioc a c))).prod volume)) :
    (∫ p : (Y × ℝ) × ℝ, (Ioo l (B p.1.1 p.1.2)).indicator
       (fun u => fderiv ℝ (W p.1.1) (p.1.2,u) (1,0)) p.2
       ∂(μ.prod (volume.restrict (Ioc a c))).prod volume) =
      -(∫ y, (∫ x in Ioc a c, deriv (B y) x * W y (x,B y x)) ∂μ) := by
  let A : Set ((Y × ℝ) × ℝ) := {p | l < p.2 ∧ p.2 < B p.1.1 p.1.2}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hB.measurable.comp measurable_fst))
  have he : (fun p : (Y × ℝ) × ℝ => (Ioo l (B p.1.1 p.1.2)).indicator
      (fun u => fderiv ℝ (W p.1.1) (p.1.2,u) (1,0)) p.2) =
      A.indicator (fun p => fderiv ℝ (W p.1.1) (p.1.2,p.2) (1,0)) := by
    funext p
    rw [Set.indicator_apply,Set.indicator_apply]
    rfl
  refine nullFlux_horizontal_box_fubini μ (l:=l) (m:=l) (n:=h) hac le_rfl
    (W:=W) (D:=fun y p => fderiv ℝ (W y) p (1,0)) (H:=B) ?_ ?_
  · rw [he]
    exact hI.indicator hA
  · apply Filter.Eventually.of_forall
    intro y
    have hA0 : (fun t => W y (a,t)) = 0 := funext fun t => (hFace y t).1
    have hC0 : (fun t => W y (c,t)) = 0 := funext fun t => (hFace y t).2
    refine ⟨K,hW y,(hLip y).lipschitzOnWith,fun x _ => hRange y x,?_,?_,fun _ _ => rfl⟩
    · change (∫ t in l..B y a, W y (a,t)) = 0
      rw [hA0]
      exact intervalIntegral.integral_zero
    · change (∫ t in l..B y c, W y (c,t)) = 0
      rw [hC0]
      exact intervalIntegral.integral_zero

end
end EMClassification
#print axioms EMClassification.nullArea_horizontal_global
