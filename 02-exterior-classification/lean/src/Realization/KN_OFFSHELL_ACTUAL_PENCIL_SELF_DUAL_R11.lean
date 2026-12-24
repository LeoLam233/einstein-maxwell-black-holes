import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_METRIC_REGULAR_R10
import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_DATA_R13
import TOD2_REALIZATION_KN_OFFSHELL_ORIENTED_FRAME_FORM_READ_R9

/-! The original complex pencil, built as actual dA, is self-dual
for the exact positively oriented original KN metric. The original
Ernst and Maxwell fields inherit this at the same written point. -/
namespace EMClassification.KNConverse
open Set Filter Function Tod4
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem kn_offshell_actual_positive_pencil_self_dual
    (P:Parameters) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P)) :
    IsWrittenSelfDual (actualKNWrittenMetric P) (actualKNWrittenPencil P.spin) y := by
  let J := fun z:SpaceTimeModel=>knOrientedPhysicalCoframe (radialA P (axisRead 1 z))
    P.spin (actualKNWrittenS z) (radialDelta P (axisRead 1 z)) (sigma P (axisRead 1 z) (actualKNWrittenS z))
  let Q := fun z=>scaleForm ((knWrittenComplexU P.spin z)^2) (originalKNOrientedFramePencil J z)
  obtain ⟨r0,s0,_,d0,g0⟩ := kn_offshell_actual_written_exterior_positivity P y hy
  obtain ⟨ori,frame⟩ := kn_offshell_actual_written_metric_frame P y hy
  have dual : IsWrittenSelfDual (actualKNWrittenMetric P) Q y :=
    actual_writtenSelfDual_complex_scale _ _ _ y
      (kn_oriented_original_frame_pair_is_physically_self_dual _ J y ori frame)
  have same (i j:Fin 4) : actualKNWrittenPencil P.spin y i j=Q y i j := by
    rw [kn_actual_positive_chart_pencil_read_exact P.spin y r0 i j]
    have W := kn_original_actual_pencil_equals_scaled_coframe_forms P.spin (axisRead 1 y)
      (actualKNWrittenS y) (radialDelta P (axisRead 1 y)) (sigma P (axisRead 1 y) (actualKNWrittenS y))
      (-axisRead 2 y) (by unfold actualKNWrittenS; rw [neg_sq]) s0 d0 g0 i j
    unfold Q scaleForm originalKNOrientedFramePencil J
    exact congrArg (fun v:ℂ=>(knWrittenComplexU P.spin y)^2*v) W.symm
  have R : readRealTwo (actualKNWrittenPencil P.spin) y=readRealTwo Q y := by
    ext i j
    exact congrArg Complex.re (same i j)
  have I : readImagTwo (actualKNWrittenPencil P.spin) y=readImagTwo Q y := by
    ext i j
    exact congrArg Complex.im (same i j)
  have point (F₁ F₂:Cov2) (h:F₁ y=F₂ y) :
      hodgeTwo (actualKNWrittenMetric P) F₁ y=hodgeTwo (actualKNWrittenMetric P) F₂ y := by
    ext i j
    simp only [hodgeTwo,raiseTwo,h]
  constructor
  · rw [point _ _ R,I]
    exact dual.1
  · rw [point _ _ I,R]
    exact dual.2

theorem kn_offshell_actual_Ernst_and_EM_self_dual
    (P:Parameters) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P)) :
    IsWrittenSelfDual (actualKNWrittenMetric P) (actualKNWrittenCorrected P) y ∧
    IsWrittenSelfDual (actualKNWrittenMetric P) (actualKNWrittenEM P) y :=
  ⟨actual_writtenSelfDual_complex_scale _ _ (fun _=> -2) y
    (kn_offshell_actual_positive_pencil_self_dual P y hy),
   actual_writtenSelfDual_complex_scale _ _ (fun _=>(P.charge:ℂ)) y
    (kn_offshell_actual_positive_pencil_self_dual P y hy)⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_offshell_actual_positive_pencil_self_dual
#print axioms EMClassification.KNConverse.kn_offshell_actual_Ernst_and_EM_self_dual
