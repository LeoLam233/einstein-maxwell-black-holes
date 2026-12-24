import TOD4_GRAPH_ACTUAL_OUTER_ORIGINAL_RECEIPT_TWIST_ALL_PHYSICAL_WORDS_R7
import integration_tod3.RestActualKomarSameADMClosedSphere
import integration_tod3.StationaryActualGenericChartMetric

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic EMClassification.Tod3.StationaryRicci
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The same zero-normalized original primitive is smooth on the
true harmonic spatial end, directly from its physical derivative.
It is not necessary to assert a four-dimensional global primitive
on regions where the receipt has not identified the inverse chart. -/
theorem actualOuter_original_receipt_normalized_twist_smooth_on_its_own_end
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ) :
    let ψ := restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    ContDiffOn ℝ ∞ (fun x=>ψ (restTimeWrittenSlice τ x)) (restActualExteriorOpen D.productRadius) := by
  intro ψ
  let C := D.A.toPhysicalChart
  let K := restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
  let z := restTimeWrittenSlice τ
  let O := restActualExteriorOpen D.productRadius
  let φ := fun x=>ψ (z x)
  let A := fun x=>(chartB K (z x) (eAxis 0)).comp restSpatialToSpaceTime
  have der (x : SpaceModel) (X : x∈O) : HasFDerivAt φ (A x) x := by
    obtain ⟨Xv,Xf,Xfloor,_⟩ := D.simultaneousCut x X
    exact (rest_mass_actual_original_receipt_twist_derivative_same_harmonic_field H τ D (z x) Xv Xf Xfloor).comp
      x (rest_time_written_slice_hasFDerivAt τ x)
  have zV : MapsTo z O D.V := fun x X=>(D.simultaneousCut x X).1
  have Kreg : ContDiffOn ℝ ∞ (chartB K) D.V :=
    actual_chartMetricCLM_smooth K D.V (rest_actual_written_Komar_smooth C)
  have zS : ContDiffOn ℝ ∞ z O := (actualOuter_same_rest_time_cut_has_true_smooth_affine_inclusion τ).contDiffOn
  have AS : ContDiffOn ℝ ∞ A O := ((Kreg.comp zS zV).clm_apply contDiffOn_const).clm_comp contDiffOn_const
  apply (contDiffOn_infty_iff_fderiv_of_isOpen (rest_actual_exterior_isOpen _)).mpr
  exact ⟨fun x X=>(der x X).differentiableAt.differentiableWithinAt,AS.congr (fun x X=>(der x X).fderiv)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_original_receipt_normalized_twist_smooth_on_its_own_end
