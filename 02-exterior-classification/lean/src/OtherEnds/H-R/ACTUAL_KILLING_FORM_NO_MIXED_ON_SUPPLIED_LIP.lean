import TOD6_OTHER_END_ACTUAL_NATIVE_KILLING_DERIVATIVE_PRESERVES_SUPPLIED_LIP
import TOD6_OTHER_END_ACTUAL_SELECTED_NATIVE_KILLING_DERIVATIVE_LIP_PRESERVED
import TOD6_OTHER_END_ACTUAL_NATIVE_CONGRUENCE_READS_PHYSICAL_FORMS_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1400000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

theorem OriginalKIDEndContext.other_end_actual_Killing_form_no_mixed_on_supplied_same_lip
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (p : M)
    (D : Q.raw.OriginalOneSideCornerJetBox p)
    (hKT :
      let V := OriginalCornerTransversePlane D.axis
      let z := extChartAt STModel p p
      let J := fun y : V => z+D.frame (D.timeActualLip y,D.spatialActualLip y)
      ∀ᶠ y in 𝓝 (0:V),
        let K := Tod4.writtenGenerator Q.raw.flow p (J y)
        originalCornerAmbientConormal D.frame
          (fderiv ℝ D.lowerSpatialContinuation (D.spatialActualLip y)) K = 0 ∧
        originalCornerAmbientConormal D.frame
          (fderiv ℝ D.upperSpatialContinuation (D.spatialActualLip y)) K = 0) :
      let V := OriginalCornerTransversePlane D.axis
      let G := coordTensor Q.raw.g p
      let z := extChartAt STModel p p
      let j := fun y : V => z+D.frame (D.timeActualLip y,D.spatialActualLip y)
      let n₁ := -chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)) z
      let n₂ := -chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)) z
      let F : ActualCovector M := fun y => Q.raw.g y (Q.raw.T y)
      ∀ u : V, actualExteriorOne F p (chartBackward p p (fderiv ℝ j 0 u)) (chartBackward p p n₁) = 0 ∧
        actualExteriorOne F p (chartBackward p p (fderiv ℝ j 0 u)) (chartBackward p p n₂) = 0 := by
  have hCov := Q.other_end_actual_Killing_derivative_preserves_supplied_same_lip p D hKT
  intro V G z j n₁ n₂ F u
  have hp : p ∈ (extChartAt STModel p).source := mem_extChartAt_source p
  have hz : z ∈ (extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  obtain ⟨_,_,hRead⟩ := Q.other_end_actual_real_Killing_derivative_reads_same_two_form p z hz
  let A := anyEnd_normChartNablaAsLinear G (Tod4.writtenGenerator Q.raw.flow p) z
  have one (n : SpaceTimeModel) (hn : chartB G z n (A (fderiv ℝ j 0 u)) = 0) :
      actualExteriorOne F p (chartBackward p p (fderiv ℝ j 0 u)) (chartBackward p p n) = 0 := by
    have hForm := hRead (fderiv ℝ j 0 u) n
    have hSym := chartB_symm Q.raw.g Q.raw.lorentz p z (A (fderiv ℝ j 0 u)) n
    change chartB (coordTensor (actualExteriorOne F) p) z (fderiv ℝ j 0 u) n =
      2*chartB G z (A (fderiv ℝ j 0 u)) n at hForm
    rw [hSym,hn,mul_zero] at hForm
    have hChart := chartB_read_at_source (actualExteriorOne F) p p hp (fderiv ℝ j 0 u) n
    exact hChart.symm.trans hForm
  exact ⟨one n₁ (hCov u).1,one n₂ (hCov u).2⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_Killing_form_no_mixed_on_supplied_same_lip