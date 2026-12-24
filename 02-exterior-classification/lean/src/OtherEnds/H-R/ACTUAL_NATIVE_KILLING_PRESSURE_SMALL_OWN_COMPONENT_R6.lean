import TOD6_OTHER_END_ACTUAL_COMPONENT_GENUINE_PRESSURE_VANISHES_R6
import TOD6_OTHER_END_ACTUAL_ORIGINAL_FAR_PRESSURE_ALL_NORMALS_R3
import TOD6_OTHER_END_ACTUAL_PRESSURE_BOTH_SIGNS_SAME_ROOM_JETS_R3
import TOD6_OTHER_END_ACTUAL_NATIVE_RAISED_TIME_ROW_WHOLE_LIMIT_R9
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

/-- Apply the area estimate to the genuine Killing row, or to its actual
dual, rather than to an abstract field assumed to satisfy derivative bounds.
For every true normal this same decaying quantity is the physical pairing. -/
theorem other_end_actual_native_killing_pressure_small_on_original_marked_component
    (x₀ : Q.raw.outside) (hx₀ : x₀ ∈ Q.raw.cutInExterior)
    (r₀ t₀ : ℝ) (hDis : Disjoint (endTail Q.selectedEnd.ι r₀) (endTail Q.raw.selectedEnd.ι t₀))
    (s : ℝ) (hs : s=1 ∨ s= -1) (dual : Bool) :
    ∃ b ≥ Q.selectedEnd.R₀, ∃ P : X → ℝ,
      Q.OtherEndComponentPressure x₀ b (Q.otherEndNativeRealRaisedField s dual) P ∧
      (∀ x : SpaceModel, b < ‖x‖ → ∀ l : X, l.point = Q.selectedEnd.ι x →
        l.point ∉ Q.raw.outside → ∀ v,
        OtherEndExactWrittenSideUnitNormalAt Q.selectedEnd.ι x l.germ (Q.endMetric x) v →
        P l = endMatrixPair (Q.endMetric x) (Q.otherEndNativeRealRaisedField s dual x) v) ∧
      ∀ ε > 0, ∃ B, ∀ y : SpaceModel, B < ‖y‖ → ∀ l : X,
        l.point = Q.selectedEnd.ι y → l.point ∉ Q.raw.outside →
        l ∈ closure {k | ∃ q ∈ Q.raw.cutComponent x₀, q.val = k.point} → |P l| < ε := by
  obtain ⟨b,hb,_,_,G,P,_,hReceipt⟩ := Q.other_end_actual_original_far_boundary_pressure_and_all_unit_normals s hs dual
  let U := Q.otherEndNativeRealRaisedField s dual
  have hLocal (x : SpaceModel) (hx : b < ‖x‖) (l : X) (he : l.point = Q.selectedEnd.ι x)
      (ho : l.point ∉ Q.raw.outside) :
      (∃ e, OtherEndWrittenInwardPressureAt Q.selectedEnd.ι x e l.germ (fun z => (Q.endMetric z)⁻¹) U (P l)) ∧
      (∀ v, OtherEndExactWrittenSideUnitNormalAt Q.selectedEnd.ι x l.germ (Q.endMetric x) v →
        P l = endMatrixPair (Q.endMetric x) (U x) v) := by
    obtain ⟨hG,hRad,hValue,_,hAll⟩ := hReceipt l ⟨ho,x,hx,he⟩
    have hEq : G l = x := congrArg Subtype.val (Q.selectedEnd.embedded.injective
      (a₁:=⟨G l,hb.trans_lt hRad⟩) (a₂:=⟨x,hb.trans_lt hx⟩) (hG.symm.trans he))
    rw [←hEq]
    exact ⟨hValue,fun v hv => (hAll v hv).2.1⟩
  have hP : Q.OtherEndComponentPressure x₀ b U P := fun x hx _ l he ho _ => (hLocal x hx l he ho).1
  obtain ⟨u,hLim⟩ := Q.other_end_actual_native_raised_time_row_whole_far_limit s dual
  obtain ⟨rJ,_,C,hC,hJets⟩ := Q.other_end_actual_pressure_dual_signs_pay_both_same_room_jets s dual
  have hJ : Q.OtherEndComponentPressureJets U rJ C := fun y hy l D => hJets y hy l D false
  exact ⟨b,hb,P,hP,fun x hx l he ho => (hLocal x hx l he ho).2,
    Q.other_end_actual_component_intrinsic_pressure_tends_to_zero_from_same_jet_price
      x₀ hx₀ r₀ t₀ hDis U u hLim P b rJ C hC hP hJ⟩

end OriginalKIDEndContext
end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_killing_pressure_small_on_original_marked_component
