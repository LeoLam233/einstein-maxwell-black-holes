import TOD6_OTHER_END_ACTUAL_NATIVE_CORNER_TWO_NORMALIZED_SPATIAL_VELOCITIES_R2
import TOD6_OTHER_END_ACTUAL_CORNER_ORIGINAL_NATIVE_T_ORTHOGONALITY_BOTH_R4

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- The true two normalized velocities and the two exact stationary
orthogonalities use the same original D and the same native KID slots. -/
theorem OriginalKIDEndContext.other_end_actual_original_corner_two_native_unit_velocities_and_T
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ D : Q.raw.OriginalOneSideCornerJetBox (Q.selectedEnd.ι x),
      let p := Q.selectedEnd.ι x
      let G := coordTensor Q.raw.g p
      let z := extChartAt STModel p p
      let qNeg := originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)
      let qPos := originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)
      let kNeg := chartBackward p p (-chartGradient G qNeg z)
      let kPos := chartBackward p p (-chartGradient G qPos z)
      let J := mfderiv CutModel STModel Q.selectedEnd.ι x
      let n := Q.selectedEnd.normal x
      FutureTimelike Q.raw.g Q.raw.timeDirection p (chartBackward p p (D.frame (1,0))) →
      ∃ v w : SpaceModel, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        kNeg = a • (n+J v) ∧ kPos = b • (n+J w) ∧
        Q.raw.g p (J v) (J v) = 1 ∧ Q.raw.g p (J w) (J w) = 1 ∧
        (∑ i : Ix4, Q.normOriginalKIDValueVec x i * Fin.cases 1 (fun j : Ix3 => v j) i) = 0 ∧
        (∑ i : Ix4, Q.normOriginalKIDValueVec x i * Fin.cases 1 (fun j : Ix3 => w j) i) = 0 := by
  obtain ⟨R,hR,hNorm⟩ :=
    Q.raw.other_end_actual_far_corner_both_true_normals_normalize_in_native_cut Q.selectedEnd
  refine ⟨R,hR,?_⟩
  intro x hx D p G z qNeg qPos kNeg kPos J n hFuture
  obtain ⟨⟨v,a,ha,hVa,hV⟩,⟨w,b,hb,hWb,hW⟩⟩ := hNorm x hx D hFuture
  obtain ⟨hTv,hTw⟩ := Q.other_end_actual_same_corner_two_native_T_contractions_zero x v w D
    ⟨a,ha,hVa⟩ ⟨b,hb,hWb⟩
  exact ⟨v,w,a,b,ha,hb,hVa,hWb,hV,hW,hTv,hTw⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_original_corner_two_native_unit_velocities_and_T