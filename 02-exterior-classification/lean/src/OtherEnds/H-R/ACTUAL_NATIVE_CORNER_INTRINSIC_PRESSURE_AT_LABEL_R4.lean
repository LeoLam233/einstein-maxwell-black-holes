import TOD6_OTHER_END_ACTUAL_INTRINSIC_WRITTEN_PRESSURE_CAP_ALL_RAYS_R4
import TOD6_OTHER_END_ACTUAL_FAR_CORNER_COMPATIBLE_ACTUAL_PRESSURES_R5
import TOD6_OTHER_END_ACTUAL_DISTINCT_UNIT_VELOCITIES_COMMON_INWARD
import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_NO_FINITE_ESCAPE_R2
open Set Filter Function Metric
open scoped Topology ContDiff Manifold Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace M] [BorelSpace M]

/-- The exact two-form pressures at a genuine original corner are valid
in the original physically marked sector, including positive coincident
spatial rays. Both local upward tests are paid by the same true pair. -/
theorem OriginalKIDEndContext.other_end_actual_corner_produces_intrinsic_pressure
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (hS : s=1 ∨ s= -1) :
    ∃ R : ℝ, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
        l.point = Q.selectedEnd.ι x → l.point ∈ Q.raw.HplusClosed → l.point ∈ Q.raw.HminusClosed →
        ∀ dual : Bool, ∃ e : SpaceModel, ∃ P : ℝ,
          OtherEndWrittenInwardPressureAt Q.selectedEnd.ι x e l.germ
            (fun y => (Q.endMetric y)⁻¹) (Q.otherEndNativeRealRaisedField s dual) P := by
  obtain ⟨R,hR⟩ := Q.other_end_actual_far_corner_produces_same_cut_compatible_pressures s hS
  obtain ⟨R₁,_,hFloor⟩ := Q.raw.other_end_arbitrary_metricFloor Q.selectedEnd
  refine ⟨max R R₁,?_⟩
  intro x hx l hL hP hM dual
  obtain ⟨side,f,g,v,w,c,d,_,_,_,hSide,hf,hg,hF,hG,hsg,hc,hd,hvw,hDf,hDg,hv,hw,hPair⟩ :=
    hR x ((le_max_left _ _).trans_lt hx) l hL hP hM
  let B := Q.raw.otherEndActualCutBilinear Q.selectedEnd x
  let E := Q.selectedEnd
  let J := mfderiv CutModel STModel E.ι x
  let I : SpaceModel → Matrix Ix3 Ix3 ℝ := fun y => (Q.endMetric y)⁻¹
  let U := Q.otherEndNativeRealRaisedField s dual
  have hb (u z : SpaceModel) : B u z = Q.raw.g (E.ι x) (J u) (J z) :=
    Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric E x u z
  have hbPos (u : SpaceModel) (hu : u ≠ 0) : 0 < B u u := by
    rw [hb]
    exact (show (0:ℝ) < (1/2)*‖u‖^2 by positivity).trans_le
      (hFloor x ((le_max_right _ _).trans_lt hx) u)
  have hbSym : B v w = B w v := by
    rw [hb,hb]
    exact actualMetric_symmetry Q.raw.g Q.raw.lorentz _ _ _
  obtain ⟨hfP,hgP⟩ := other_end_actual_distinct_unit_velocities_have_same_inward_direction
    B v w hbSym ((hb v v).trans hv) ((hb w w).trans hw) hvw hbPos
  refine ⟨w-v,otherEndWrittenInwardPairing I f U x,side,f,g,hSide.symm,hsg,hf,hg,
    hF.differentiableAt (by simp),hG.differentiableAt (by simp),?_,?_,rfl,hPair dual⟩
  · rw [hDf,←hb]
    exact mul_pos hc hfP
  · rw [hDg,←hb]
    exact mul_pos hd hgP

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_corner_produces_intrinsic_pressure
