import TOD2_CORNER_GNC_ACTUAL_PERIOD_COMPACT_REUSE_R2
import TOD2_CORNER_GNC_ACTUAL_LOG_QUADRANT_FOUR_COORDINATES_R5

namespace EMClassification.WedgeEdge
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Interval
noncomputable section
set_option autoImplicit false

def gncActualMeanOnOriginalTimeZero (P:ℝ) (f:SpaceTimeModel→ℝ) (x:SpaceTimeModel) : ℝ :=
  gncActualNormalizedTimeAverage P f (gncActualGaussianEraseTime x)

theorem gnc_actual_erase_time_is_invariant_in_stationary_direction
    (x:SpaceTimeModel) (t:ℝ) :
    gncActualGaussianEraseTime (x+t • eAxis 0)=gncActualGaussianEraseTime x := by
  have E : gncActualGaussianEraseTime (eAxis 0)=0 := by
    rw [gnc_actual_gaussian_erase_time_is_original_shift]
    simp [axisRead,eAxis]
  rw [map_add,map_smul,E,smul_zero,add_zero]

theorem gnc_actual_compact_period_mean_has_original_sheet_jets
    (O:Set SpaceTimeModel) (o:IsOpen O) (f:SpaceTimeModel→ℝ)
    (T:∀x∈O,∀s:ℝ,x+s • eAxis 0∈O) (Q:∀n:ℕ,gncActualTimeFlatOrder O n f)
    (P:ℝ) :
    ContDiffOn ℝ ∞ (gncActualMeanOnOriginalTimeZero P f) O ∧
    (∀x:SpaceTimeModel,∀s:ℝ,
       gncActualMeanOnOriginalTimeZero P f (x+s • eAxis 0)=gncActualMeanOnOriginalTimeZero P f x) ∧
    (∀n:ℕ,gncRealSheetVanishBelow O (fun x=>f x-gncActualMeanOnOriginalTimeZero P f x) n) := by
  let E:=gncActualGaussianEraseTime
  let G:=gncActualNormalizedTimeAverage P f
  have F:= (Q 0).1
  have ES : MapsTo E O O := by
    intro x X
    rw [gnc_actual_gaussian_erase_time_is_original_shift]
    exact T x X (-axisRead 0 x)
  have GS : ContDiffOn ℝ ∞ G O := gnc_actual_time_mean_normalized_is_smooth O o f F T P
  have MS : ContDiffOn ℝ ∞ (gncActualMeanOnOriginalTimeZero P f) O :=
    GS.comp E.contDiff.contDiffOn ES
  refine ⟨MS,fun x s=>?_,?_⟩
  · unfold gncActualMeanOnOriginalTimeZero
    rw [gnc_actual_erase_time_is_invariant_in_stationary_direction]
  · intro n x X x0 j _
    have V (s:ℝ) : gncActualRealRadialWord j f (E x+(P*s) • eAxis 0)=gncActualRealRadialWord j f x := by
      rw [show E x=x+(-axisRead 0 x) • eAxis 0 from gnc_actual_gaussian_erase_time_is_original_shift x,
        add_assoc,←add_smul]
      exact gnc_actual_all_flat_orders_make_every_same_sheet_radial_word_constant O o f T Q x X x0 _ j
    have I : gncActualNormalizedTimeAverage P (gncActualRealRadialWord j f) (E x)=gncActualRealRadialWord j f x := by
      unfold gncActualNormalizedTimeAverage
      have h : (fun s=>gncActualRealRadialWord j f (E x+(P*s) • eAxis 0))=
          fun _=>gncActualRealRadialWord j f x := funext V
      rw [h]
      simp [intervalIntegral.integral_const]
    rw [gnc_actual_real_radial_word_sub f (gncActualMeanOnOriginalTimeZero P f) O o F MS j x X]
    change gncActualRealRadialWord j f x-gncActualRealRadialWord j (fun z=>G (E z)) x=0
    rw [gnc_actual_erase_time_preserves_same_radial_words O o G GS T x X j,
      gnc_actual_time_mean_normalized_reads_all_radial_words O o f F T P j (ES X),I,sub_self]

def gncActualMeanSmoothQuadrantCore (κ:ℝ) (x:SpaceTimeModel) : SpaceTimeModel :=
  (κ*axisRead 0 x*axisRead 1 x/2) • eAxis 1+(axisRead 2 x) • eAxis 2+(axisRead 3 x) • eAxis 3

theorem gnc_actual_mean_smooth_quadrant_core_is_polynomial (κ:ℝ) :
    ContDiff ℝ ∞ (gncActualMeanSmoothQuadrantCore κ) := by
  unfold gncActualMeanSmoothQuadrantCore
  fun_prop

theorem gnc_actual_mean_erases_the_exact_log_pole (κ:ℝ) (x:SpaceTimeModel) :
    gncActualGaussianEraseTime (gncActualLogQuadrant κ x)=gncActualMeanSmoothQuadrantCore κ x := by
  have E (i:Ix4) : gncActualGaussianEraseTime (eAxis i)=(if i=0 then 0 else eAxis i) := by
    rw [gnc_actual_gaussian_erase_time_is_original_shift]
    fin_cases i <;> simp [axisRead,eAxis]
  unfold gncActualLogQuadrant gncActualMeanSmoothQuadrantCore
  rw [map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,E,E,E,E]
  simp

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_compact_period_mean_has_original_sheet_jets
#print axioms EMClassification.WedgeEdge.gnc_actual_mean_erases_the_exact_log_pole
