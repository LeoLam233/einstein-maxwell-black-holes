import TOD6_OTHER_END_ACTUAL_NATIVE_CUT_NORMAL_SCALING_NULL
import TOD6_OTHER_END_ACTUAL_NORMALIZED_CORNER_NULL_READS_ORIGINAL_CUT_SHIFT_R2
import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_NO_FINITE_ESCAPE_R2
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

/-- The true normalized corner null line has exactly the original
future normal plus its own original spatial Cartesian direction on
any sufficiently far marked tail. -/
theorem other_end_actual_far_native_normalized_null_has_original_spatial_direction
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) :
    ∃ R ≥ E.R₀, ∀ (x : SpaceModel), R < ‖x‖ →
      ∀ k : TVec (E.ι x), H.g (E.ι x) k k = 0 → H.g (E.ι x) (E.normal x) k = -1 →
      let J := mfderiv CutModel STModel E.ι x
      ∃! v : SpaceModel, k = E.normal x + J v ∧ H.g (E.ι x) (J v) (J v) = 1 := by
  obtain ⟨R,hR,hG⟩ := H.other_end_arbitrary_metricFloor E
  refine ⟨R,hR,?_⟩
  intro x hx k hk hkn
  let p := E.ι x
  let J : SpaceModel →L[ℝ] SpaceTimeModel := mfderiv CutModel STModel E.ι x
  let B : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel →ₗ[ℝ] ℝ := {
    toFun := fun u => (H.g p u).toLinearMap
    map_add' := by
      intro u v
      apply LinearMap.ext
      intro w
      exact congrArg (fun A : SpaceTimeModel →L[ℝ] ℝ => A w) (map_add (H.g p) u v)
    map_smul' := by
      intro s u
      apply LinearMap.ext
      intro w
      exact congrArg (fun A : SpaceTimeModel →L[ℝ] ℝ => A w) (map_smul (H.g p) s u) }
  have hDim : Module.finrank ℝ (ℝ × SpaceModel) = Module.finrank ℝ SpaceTimeModel := by
    simp [SpaceModel,SpaceTimeModel,Module.finrank_prod]
  have hN := E.normal_actual x (hR.trans_lt hx)
  have hP (w : SpaceModel) (hw : w ≠ 0) : 0 < B (J w) (J w) := by
    have hp : 0 < ‖w‖ := norm_pos_iff.mpr hw
    exact (show (0:ℝ) < (1/2)*‖w‖^2 by positivity).trans_le (hG x hx w)
  exact other_end_actual_normalized_null_has_unique_same_cut_spatial_vector B
    (actualMetric_symmetry H.g H.lorentz p) J.toLinearMap (E.normal x) k hN.1 hN.2.2 hP hDim hk hkn

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_far_native_normalized_null_has_original_spatial_direction
