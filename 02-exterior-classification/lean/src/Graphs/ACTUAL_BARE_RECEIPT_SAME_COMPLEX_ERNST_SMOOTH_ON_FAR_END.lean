import TOD4_GRAPH_ACTUAL_BARE_RECEIPT_SAME_NORMALIZED_TWIST_SLICE_SMOOTH
import TOD4_GRAPH_ACTUAL_OUTER_SAME_COMPLEX_END_DATA_TO_TRUE_PRESSURE_FACTORS_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
open EMClassification.Tod3.SwitchedFlux EMClassification.Tod3.RestHarmonic
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actualOuter_bare_receipt_same_complex_U_and_Phi_are_smooth_on_the_original_end
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ) :
    let C := D.A.toPhysicalChart
    let ψ := restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let U := actualWeakErnstU (fun x=>C.ernst ψ (restTimeWrittenSlice τ x))
    let Φ := fun x=>C.complexPotential (restTimeWrittenSlice τ x)
    let O := restActualExteriorOpen D.productRadius
    ContDiffOn ℝ ∞ U O ∧ ContDiffOn ℝ ∞ Φ O := by
  intro C ψ U Φ O
  let z := restTimeWrittenSlice τ
  have Zv : MapsTo z O D.V := fun x X=>(D.simultaneousCut x X).1
  have ZS : ContDiffOn ℝ ∞ z O := (actualOuter_same_rest_time_cut_has_true_smooth_affine_inclusion τ).contDiffOn
  have gs := (C.metricSmooth 0 0).comp ZS Zv
  have As := C.electricSmooth.comp ZS Zv
  have Bs := C.magneticSmooth.comp ZS Zv
  have Ts := actualOuter_original_receipt_normalized_twist_smooth_on_its_own_end H τ D
  have Us : ContDiffOn ℝ ∞ (fun x=>C.ernst ψ (z x)) O :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn ((gs.neg.sub (As.pow 2)).sub (Bs.pow 2))).add
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn Ts))
  have ps : ContDiffOn ℝ ∞ Φ O :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn As).add (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn Bs))
  exact ⟨(contDiffOn_const.sub Us).div_const 2,ps⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_bare_receipt_same_complex_U_and_Phi_are_smooth_on_the_original_end
