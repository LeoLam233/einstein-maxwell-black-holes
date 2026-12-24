import C30RTod5TheActualPairedEndShellsGenerateOneRegisteredPhysicalFillingR3
import C30RSeatEndsTheSameActuallyInstalledPhysicalDoubleReadsItsNonlinearCutoffAndFirstMetricJetInEveryTrueRescaledTransitionRoomR2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod4 Tod3.StationaryTransform Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

def originalPhysicalRatioCutoffProfile (outer:Bool)(z:E):ℝ:=
  Real.smoothTransition (if outer then axisRead 1 z-1 else 2*(1-axisRead 1 z))

theorem original_physical_ratio_cutoff_is_smooth_with_a_single_compact_bound_for_all_its_values_and_scaled_first_derivatives
    (outer:Bool)(B:Set E)(compact:IsCompact B):
    ContDiff ℝ ∞ (originalPhysicalRatioCutoffProfile outer) ∧
    ∃c≥0,∀z∈B,‖originalPhysicalRatioCutoffProfile outer z‖≤c ∧
       ‖fderiv ℝ (originalPhysicalRatioCutoffProfile outer) z‖≤c:=by
  have smooth:ContDiff ℝ ∞ (originalPhysicalRatioCutoffProfile outer):=by
    cases outer
    · exact Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub (axisRead 1).contDiff))
    · exact Real.smoothTransition.contDiff.comp ((axisRead 1).contDiff.sub contDiff_const)
  obtain ⟨a,ha⟩:=compact.exists_bound_of_continuousOn smooth.continuous.continuousOn
  obtain ⟨b,hb⟩:=compact.exists_bound_of_continuousOn (smooth.continuous_fderiv (by simp)).continuousOn
  refine ⟨smooth,max 0 (max a b),le_max_left _ _,?_⟩
  exact fun z hz=>⟨(ha z hz).trans ((le_max_left a b).trans (le_max_right _ _)),
    (hb z hz).trans ((le_max_right a b).trans (le_max_right _ _))⟩

variable {M U:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ U]
 {H:ClassificationInput (M:=M) (S:=U)} {τ:ℝ} {K:Set (C30RBase H)} {d:K→ℝ}
 {I F J Lbl:Type*}[NormedAddCommGroup F][NormedSpace ℝ F][Fintype Lbl]
 {N:RestActualOriginalPhysicalEndReceipt H τ}{Q:ActualNormalizedErnstPotentials H}
 {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) I F}{L:(ℝ×F)≃L[ℝ]SpaceModel}{S:Set ℝ}

/-- This is the one cutoff actually installed in the double. 
An arbitrary change of gap units cancels. No bound for its derivative
at unscaled radii is assumed on either physical side of the neck. -/
theorem the_cutoff_of_the_actual_installed_original_filling_and_its_differential_are_exactly_independent_of_the_true_radius_and_page_in_each_scaled_ratio_chart
    (W:C30RTod5ActualOneFillFromItsTrueRawAndAngularData N Q A L S J Lbl)(j:J)(l:Lbl)(sw:W.kind j=.switch l)
    (outer:Bool)(ε g:ℝ)(ep:0<ε)(gp:0<g)(p:E→ActualFillingDouble d)(z:E)
    (lo:W.lo l=if outer then g*ε else g*ε/4)(hi:W.hi l=if outer then 2*g*ε else 3*g*ε/4)
    (room:∀ᶠ w in 𝓝 z,p w∈W.room j ∧ d (p w).val.2=if outer then g*ε*(3-axisRead 1 w) else g*ε*(axisRead 1 w-1/4)):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let χ:=fun w:E=>W.physicalFilling.cut j (C.chart (W.home j) (p w))
    χ=ᶠ[𝓝 z]originalPhysicalRatioCutoffProfile outer ∧ χ z=originalPhysicalRatioCutoffProfile outer z ∧
       fderiv ℝ χ z=fderiv ℝ (originalPhysicalRatioCutoffProfile outer) z:=by
  intro C χ
  have eq:χ=ᶠ[𝓝 z]originalPhysicalRatioCutoffProfile outer:=by
    filter_upwards [room] with w h
    change W.trueCutoff ((C.chart (W.home j)).symm (C.chart (W.home j) (p w)))=_
    rw [(C.chart (W.home j)).left_inv (W.atHome j h.1),W.trueCutoff_reads_same_label (p w) l
      (W.sameSideRoom j l (by rw [sw];rfl) _ h.1),lo,hi,h.2]
    unfold c30rTod5ActualRadialFillCutoff originalPhysicalRatioCutoffProfile
    apply congrArg Real.smoothTransition
    cases outer <;> simp only [Bool.false_eq_true,if_false,if_true]
    · have den:3*g*ε/4-g*ε/4=g*ε/2:=by ring
      rw [den];field_simp;ring
    · have den:2*g*ε-g*ε=g*ε:=by ring
      rw [den];field_simp;ring
  exact ⟨eq,eq.self_of_nhds,eq.fderiv_eq⟩

#print axioms original_physical_ratio_cutoff_is_smooth_with_a_single_compact_bound_for_all_its_values_and_scaled_first_derivatives
#print axioms the_cutoff_of_the_actual_installed_original_filling_and_its_differential_are_exactly_independent_of_the_true_radius_and_page_in_each_scaled_ratio_chart
end
end EMClassification.C30RSeatEnds