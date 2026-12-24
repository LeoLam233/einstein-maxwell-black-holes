import TOD6_OTHER_END_ACTUAL_NATIVE_ORDINARY_STRAIGHT_HALF_REFINEMENTS_R5
import TOD6_OTHER_END_ACTUAL_ORDINARY_CUT_SIGN_SAME_UNIT_NORMAL
import TOD6_OTHER_END_ACTUAL_INTRINSIC_WRITTEN_PRESSURE_CAP_ALL_RAYS_R4
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace M] [BorelSpace M]

theorem ClassificationInput.other_end_actual_ordinary_label_is_single_exterior_germ
    (H : ClassificationInput (M:=M) (S:=S))
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hSide : (l.point ∈ H.HplusClosed ∧ l.point ∉ H.HminusClosed) ∨
      (l.point ∈ H.HminusClosed ∧ l.point ∉ H.HplusClosed)) :
    l.germ = 𝓝[H.outside] l.point := by
  obtain ⟨hFuture,hPast⟩ := H.other_end_actual_ordinary_label_has_original_visibility l
  apply other_end_actual_single_connected_side_forces_original_label
    H.outside l.point H.actualOutside_isOpen _ l rfl
  rcases hSide with ⟨hp,hm⟩ | ⟨hm,hp⟩
  · obtain ⟨V,_,_,D,_⟩ := H.original_future_horizon_smooth_physical_rigidity hp (hFuture hm)
    exact D.ordinary_actual_connected_exterior_refinements
  · obtain ⟨V,_,_,D,_⟩ := H.original_past_horizon_smooth_physical_rigidity hm (hPast hp)
    simpa only [H.horizonTimeReverse_outside] using D.ordinary_actual_connected_exterior_refinements

theorem OriginalKIDEndContext.other_end_actual_ordinary_produces_intrinsic_pressure
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
        l.point = Q.selectedEnd.ι x →
        ((l.point ∈ Q.raw.HplusClosed ∧ l.point ∉ Q.raw.HminusClosed) ∨
         (l.point ∈ Q.raw.HminusClosed ∧ l.point ∉ Q.raw.HplusClosed)) →
        ∀ U : SpaceModel → SpaceModel, ∃ e : SpaceModel, ∃ P : ℝ,
          OtherEndWrittenInwardPressureAt Q.selectedEnd.ι x e l.germ (fun y => (Q.endMetric y)⁻¹) U P := by
  obtain ⟨R,hR,hD⟩ := Q.other_end_actual_ordinary_cut_sign_same_normalized_conormal
  refine ⟨R,hR,?_⟩
  intro x hx l hL hSide U
  obtain ⟨F,v,c,h0,hF,hc,hv,hDf,hSign⟩ := hD x hx l hL hSide
  have hD₁ : fderiv ℝ F x v = c := by rw [hDf,hv,mul_one]
  have hPos : 0 < fderiv ℝ F x (c • v) := by
    rw [map_smul,smul_eq_mul,hD₁]
    exact mul_self_pos.mpr hc
  let I : SpaceModel → Matrix Ix3 Ix3 ℝ := fun y => (Q.endMetric y)⁻¹
  refine ⟨c • v,otherEndWrittenInwardPairing I F U x,?_⟩
  rw [Q.raw.other_end_actual_ordinary_label_is_single_exterior_germ l hSide,hL]
  exact other_end_actual_ordinary_one_written_pressure_is_valid_in_cap
    Q.selectedEnd.ι x (c • v) I U Q.raw.outside F h0 (hF.differentiableAt (by simp)) hPos hSign

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_ordinary_label_is_single_exterior_germ
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_ordinary_produces_intrinsic_pressure
