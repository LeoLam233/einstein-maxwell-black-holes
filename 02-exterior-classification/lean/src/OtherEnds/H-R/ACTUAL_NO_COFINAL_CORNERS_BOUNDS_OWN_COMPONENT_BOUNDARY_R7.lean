import TOD6_OTHER_END_ACTUAL_COMPONENT_GENUINE_PRESSURE_VANISHES_R6
import TOD6_OTHER_END_ACTUAL_CONSTANT_TEST_BOTH_SHEETS_SAME_ACTUAL_ROOM_R2
import TOD6_OTHER_END_ACTUAL_ORDINARY_COMPONENT_GLOBAL_PRESSURE_FOR_EVERY_TEST_R2
import TOD6_OTHER_END_ACTUAL_ONE_GENUINE_SIDE_NORMAL_FOR_THREE_AXES
open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff Matrix ENNReal
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace OriginalKIDEndContext
variable (Q : OriginalKIDEndContext (M:=M) (S:=S))
local notation "X" => OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)

/-- If the genuine marked boundary of S₀ is eventually ordinary, the three
constant end-axis tests and finite original area bound that boundary itself.
All three press the same h-unit normal. Other components are unrestricted. -/
theorem other_end_actual_no_cofinal_corners_bounds_own_component_boundary
    (x₀ : Q.raw.outside) (hx₀ : x₀ ∈ Q.raw.cutInExterior)
    (r₀ t₀ : ℝ) (hDis : Disjoint (endTail Q.selectedEnd.ι r₀) (endTail Q.raw.selectedEnd.ι t₀))
    (c : ℝ) (hOrd : ∀ y : SpaceModel, c < ‖y‖ → ∀ l : X, l.point = Q.selectedEnd.ι y →
      l.point ∉ Q.raw.outside → l ∈ closure {k | ∃ q ∈ Q.raw.cutComponent x₀, q.val = k.point} →
      ¬(l.point ∈ Q.raw.HplusClosed ∧ l.point ∈ Q.raw.HminusClosed)) :
    ∃ R, ∀ y : SpaceModel, R < ‖y‖ → ∀ l : X,
      l.point = Q.selectedEnd.ι y → l.point ∉ Q.raw.outside →
      l ∉ closure {k | ∃ q ∈ Q.raw.cutComponent x₀, q.val = k.point} := by
  classical
  obtain ⟨rN,_,hNormal⟩ := Q.other_end_actual_one_genuine_side_normal_detected_by_three_native_axes
  obtain ⟨rH,_,_,_,hData⟩ := Q.other_end_actual_same_original_cut_joint_normal_price_inputs
  have hEach (i : Ix3) : ∃ A, ∀ y : SpaceModel, A < ‖y‖ → ∀ l : X, l.point = Q.selectedEnd.ι y →
      l.point ∉ Q.raw.outside → l ∈ closure {k | ∃ q ∈ Q.raw.cutComponent x₀, q.val = k.point} →
      ∀ v, OtherEndExactWrittenSideUnitNormalAt Q.selectedEnd.ι y l.germ (Q.endMetric y) v →
        |endMatrixPair (Q.endMetric y) (endUnitAxis i) v| < 1/6 := by
    let U := fun _ : SpaceModel => endUnitAxis i
    obtain ⟨b,hb,P,hPt⟩ := Q.other_end_actual_ordinary_component_global_pressure_for_every_test x₀ c U hOrd
    have hp : Q.OtherEndComponentPressure x₀ b U P := fun y hy _ => hPt y hy
    obtain ⟨rJ,_,C,hC,hJ⟩ := Q.other_end_actual_constant_test_in_both_signed_fields_of_same_room (endUnitAxis i)
    obtain ⟨r,hSmall⟩ := Q.other_end_actual_component_intrinsic_pressure_tends_to_zero_from_same_jet_price
      x₀ hx₀ r₀ t₀ hDis U (endUnitAxis i) tendsto_const_nhds P b rJ C hC hp hJ (1/6) (by norm_num)
    refine ⟨max b (max rH r),?_⟩
    intro y hy l he ho hCl v hv
    have hyb : b < ‖y‖ := (le_max_left b _).trans_lt hy
    have hh : rH < ‖y‖ := ((le_max_left rH r).trans (le_max_right b _)).trans_lt hy
    have hhr : r < ‖y‖ := ((le_max_right rH r).trans (le_max_right b _)).trans_lt hy
    have hFar : Q.selectedEnd.R₀ < ‖y‖ := ((le_max_right c _).trans hb).trans_lt hyb
    obtain ⟨e,hW⟩ := hPt y hyb l he ho hCl
    obtain ⟨hDet,hFloor,_,_⟩ := hData y hh
    have hj : ContinuousAt Q.selectedEnd.ι y :=
      (Q.selectedEnd.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hFar)).continuousAt
    obtain ⟨_,hP'⟩ := other_end_actual_intrinsic_pressure_equals_all_own_unit_normal_pairings
      Q.selectedEnd.ι y e l.germ (Q.endMetric y) (fun z => (Q.endMetric z)⁻¹) U (P l) hj hDet rfl
      (fun w hw => (show (0:ℝ) < (1/2)*‖w‖^2 by positivity).trans_le (hFloor w)) hW
    have hEq : P l = endMatrixPair (Q.endMetric y) (endUnitAxis i) v := (hP' v hv).2
    rw [←hEq]
    exact hSmall y hhr l he ho hCl
  choose A hA using hEach
  obtain ⟨B,hB⟩ := (Set.finite_range A).bddAbove
  refine ⟨max rN B,?_⟩
  intro y hy l he ho hCl
  obtain ⟨v,hv,i,hi⟩ := hNormal y ((le_max_left rN B).trans_lt hy) l he ho
  exact (not_lt_of_ge hi.le) (hA i y (((hB (mem_range_self i)).trans (le_max_right rN B)).trans_lt hy)
    l he ho hCl v hv)

end OriginalKIDEndContext
end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_no_cofinal_corners_bounds_own_component_boundary
