import TOD2_CORNER_GNC_ACTUAL_PERIOD_MEAN_COMPACT_SHEET_JETS_R2
import TOD2_CORNER_GNC_ACTUAL_LOG_QUADRANT_PERIODIC_FLAT_COMPLETION_R11

/-! A single original real coefficient, including the factored
Maxwell and metric coefficients, is now smoothly extended by the exact
C30R average-plus-flat construction. -/
namespace EMClassification.WedgeEdge
open Set Filter Function TopologicalSpace
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

def gncActualCompletedCornerCoefficient (κ P:ℝ) (f:SpaceTimeModel→ℝ)
    (z:SpaceTimeModel) : ℝ :=
  gncActualNormalizedTimeAverage P f (gncActualMeanSmoothQuadrantCore κ z) +
    gncActualZeroOutsideOpenQuadrant
      ((fun x=>f x-gncActualMeanOnOriginalTimeZero P f x) ∘ gncActualLogQuadrant κ) z

theorem gnc_actual_periodic_same_coefficient_completion_on_two_sided_room
    (O S₀:Set SpaceTimeModel) (o:IsOpen O) (inc:S₀⊆O)
    (T:∀x∈S₀,∀s:ℝ,x+s • eAxis 0∈S₀) (TO:∀x∈O,∀s:ℝ,x+s • eAxis 0∈O)
    (P:ℝ) (P0:0<P) (κ:ℝ) (κ0:0<κ)
    (Kc:IsCompact {x∈S₀|axisRead 0 x∈Icc (0:ℝ) P})
    (Kseg:∀x∈{x∈S₀|axisRead 0 x∈Icc (0:ℝ) P},
      MapsTo (gncActualRadialSegment x) (Icc (0:ℝ) 1) {z∈S₀|axisRead 0 z∈Icc (0:ℝ) P})
    (f:SpaceTimeModel→ℝ) (Q:∀n:ℕ,gncActualTimeFlatOrder O n f)
    (Per:∀x∈O,f (x+P • eAxis 0)=f x) (U:Opens SpaceTimeModel)
    (Room:∀z∈U,0<z 0→0<z 1→gncActualLogQuadrant κ z∈S₀)
    (Core:MapsTo (gncActualMeanSmoothQuadrantCore κ) U O)
    (Width:∀z∈U,z 0≤1 ∧ z 1≤1) :
    let M:=gncActualCompletedCornerCoefficient κ P f
    ContDiffOn ℝ ∞ M U ∧
    (∀z:SpaceTimeModel,0<z 0→0<z 1→M z=f (gncActualLogQuadrant κ z)) ∧
    (∀z:SpaceTimeModel,(z 0=0∨z 1=0)→M z=
      gncActualNormalizedTimeAverage P f (gncActualMeanSmoothQuadrantCore κ z)) := by
  intro M
  have FS := (Q 0).1
  obtain ⟨MS,MP,MF⟩ := gnc_actual_compact_period_mean_has_original_sheet_jets O o f TO Q P
  let g:=fun x=>f x-gncActualMeanOnOriginalTimeZero P f x
  have GP (x:SpaceTimeModel) (X:x∈O) : g (x+P • eAxis 0)=g x := by
    unfold g
    rw [Per x X,MP]
  have RS := gnc_actual_periodic_coefficient_extends_flat_across_both_axes O S₀ o inc T TO P P0 κ κ0
    Kc Kseg g (FS.sub MS) GP MF U Room Width
  have GS := gnc_actual_time_mean_normalized_is_smooth O o f FS TO P
  refine ⟨(GS.comp (gnc_actual_mean_smooth_quadrant_core_is_polynomial κ).contDiffOn Core).add RS.1,?_ ,?_⟩
  · intro z A B
    unfold M gncActualCompletedCornerCoefficient gncActualZeroOutsideOpenQuadrant
    rw [ite_eq_left ⟨A,B⟩,←gnc_actual_mean_erases_the_exact_log_pole κ z]
    unfold gncActualMeanOnOriginalTimeZero
    simp only [Function.comp_apply]
    ring
  · intro z Z
    change _+gncActualZeroOutsideOpenQuadrant (g ∘ gncActualLogQuadrant κ) z=_
    rcases Z with Z|Z <;> simp [gncActualZeroOutsideOpenQuadrant,Z]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_periodic_same_coefficient_completion_on_two_sided_room
