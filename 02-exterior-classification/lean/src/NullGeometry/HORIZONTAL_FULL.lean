import NULL_AREA_HORIZONTAL_TRIM_R2
import NULL_AREA_HORIZONTAL_GLOBAL_R3

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Horizontal FTC after removing the artificial endpoints.
These endpoint hypotheses follow from a compact cut-off and will
not appear in the actual manifold-coordinate statement. -/
theorem nullArea_horizontal_full {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [SFinite μ] {a c l h : ℝ} (hac : a < c)
    {B : Y → ℝ → ℝ} {K : NNReal} (hB : Continuous (fun p : Y × ℝ => B p.1 p.2))
    (hLip : ∀ y, LipschitzWith K (B y)) (hRange : ∀ y x, B y x ∈ Icc l h)
    {W : Y → ℝ × ℝ → ℝ} (hW : ∀ y, ContDiff ℝ 1 (W y))
    (hw0 : ∀ y x t, x ∉ Ioo a c → W y (x,t) = 0 ∧ fderiv ℝ (W y) (x,t) (1,0) = 0)
    (hI : Integrable (fun p : (Y × ℝ) × ℝ => fderiv ℝ (W p.1.1) (p.1.2,p.2) (1,0))
      ((μ.prod volume).prod volume))
    (hTrace : Integrable (fun p : Y × ℝ => deriv (B p.1) p.2 * W p.1 (p.2,B p.1 p.2))
      (μ.prod volume)) :
    (∫ p : (Y × ℝ) × ℝ, (Ioo l (B p.1.1 p.1.2)).indicator
       (fun u => fderiv ℝ (W p.1.1) (p.1.2,u) (1,0)) p.2 ∂(μ.prod volume).prod volume) =
      -(∫ p : Y × ℝ, deriv (B p.1) p.2 * W p.1 (p.2,B p.1 p.2) ∂μ.prod volume) := by
  let A : Set (Y × ℝ) := Set.univ ×ˢ Ioc a c
  let T : Y × ℝ → ℝ := fun p => deriv (B p.1) p.2 * W p.1 (p.2,B p.1 p.2)
  have hA : μ.prod (volume.restrict (Ioc a c)) = (μ.prod volume).restrict A := by
    rw [← Measure.prod_restrict]
    exact congrArg (fun ν : Measure Y => ν.prod (volume.restrict (Ioc a c))) Measure.restrict_univ.symm
  have hAI : Integrable T (μ.prod (volume.restrict (Ioc a c))) :=
    hA.symm ▸ hTrace.restrict
  have hD : Integrable (fun p : (Y × ℝ) × ℝ => fderiv ℝ (W p.1.1) (p.1.2,p.2) (1,0))
      ((μ.prod (volume.restrict (Ioc a c))).prod volume) := by
    rw [hA,Measure.restrict_prod_eq_prod_univ]
    exact hI.restrict
  have hfaces : ∀ y t, W y (a,t) = 0 ∧ W y (c,t) = 0 :=
    fun y t => ⟨(hw0 y a t (fun h => lt_irrefl _ h.1)).1,(hw0 y c t (fun h => lt_irrefl _ h.2)).1⟩
  have hv := nullArea_horizontal_global μ hac.le hB hLip hRange hW hfaces hD
  rw [← integral_prod T hAI] at hv
  rw [hA] at hv
  have hTraceEq : A.indicator T = T := by
    funext p
    by_cases hx : p.2 ∈ Ioc a c
    · exact indicator_of_mem (show p ∈ A from ⟨mem_univ _,hx⟩) _
    · rw [indicator_of_notMem (show p ∉ A from fun h => hx h.2)]
      change 0 = deriv (B p.1) p.2 * W p.1 (p.2,B p.1 p.2)
      rw [(hw0 p.1 p.2 _ (fun h => hx ⟨h.1,h.2.le⟩)).1,mul_zero]
  rw [← integral_indicator (MeasurableSet.univ.prod measurableSet_Ioc),hTraceEq] at hv
  rw [← hA] at hv
  refine (nullArea_horizontal_trim μ (a:=a) (c:=c) _ ?_).trans hv
  intro p hp
  by_cases hh : p.2 ∈ Ioo l (B p.1.1 p.1.2)
  · rw [indicator_of_mem hh]
    exact (hw0 p.1.1 p.1.2 p.2 (fun h => hp ⟨h.1,h.2.le⟩)).2
  · exact indicator_of_notMem hh _

end
end EMClassification
#print axioms EMClassification.nullArea_horizontal_full
