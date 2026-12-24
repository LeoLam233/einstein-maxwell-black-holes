import integration_tod3.RestActualOriginalGraphNativeADMBook
import integration_tod3.RestActualOriginalHarmonicKomarLens
import integration_tod3.RestActualNativeSectionRankFromOriginalProduct

/-! The physical Komar book on the already selected original ADM atlas.
The section used to pull the *closed* Komar form is the harmonic reference
section of the same DOC product, not a separately selected chart or copy
of the exterior. Its normalization is the identical original Killing scale. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2350000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem RestMassActualOneGraphNativeADMBook.same_original_closed_Komar
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
    {D : RestActualOriginalPhysicalEndReceipt H τ} {u : OrbitSpace H.flow H.outside→ℝ}
    {e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K : RestMassActualOneGraphNativeADMBook H τ D u e)
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)) :
    ∃ B : RestActualSpatialClosedOrientedTwo K.atlas,
      ∀ R≥max D.productRadius K.late.R,∀ y∈restActualExteriorOpen R,
        let C := (restMassActualSameOriginalWholeStationaryShear H τ D D.cutRadius le_rfl).toPhysicalChart
        let W := restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
        B.sign K.p y=C.orientation ∧
          ∀ i j : Ix3,B.form K.p y i j=W (restTimeWrittenSlice τ y) i.succ j.succ := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside) := H.actualOrbitIsManifold
  let L : RestActualNativeSection K.atlas H.outside :=
    restMassActualNativeSectionFromOriginalProduct D.product D.productSmooth K.smoothCharts.2
  have rank (q : OrbitSpace H.flow H.outside) (y : SpaceModel) (hy : y∈(K.atlas.chart q).target) :
      let w := L.lift ∘ (K.atlas.chart q).symm
      (restMassActualNativeSectionAmbientFrame H w (w y) y).det≠0 :=
    rest_mass_actual_native_section_rank_from_smooth_original_product D.product
      D.productSmooth D.productInverseSmooth D.flow K.smoothCharts.1 K.smoothCharts.2 q y hy
  refine ⟨(L.originalCorrectedKomarBook D.orientation D.electric D.magnetic D.dElectric D.dMagnetic rank).scale
    D.a⁻¹, ?_⟩
  intro R RR
  have tar : restActualExteriorOpen R⊆(K.atlas.chart K.p).target :=
    fun _ h=>K.endChart ((le_max_right D.productRadius K.late.R).trans_lt (RR.trans_lt h))
  have lenses (y : SpaceModel) (hy : y∈restActualExteriorOpen R) :
      Nonempty (RestMassActualHarmonicKomarLens D.A.toPhysicalChart L D.orientation
          D.electric D.magnetic K.p y τ D.a⁻¹) := by
    have exactCut : L.lift ∘ (K.atlas.chart K.p).symm=ᶠ[𝓝 y]
      (fun x=>restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart
        (restTimeWrittenSlice τ x)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).eventually_mem hy] with w hw
      change (D.product (0,(K.atlas.chart K.p).symm w)).val=_
      rw [K.chartEq]
      apply cut
      rw [← K.chartEq]
      exact tar hw
    obtain ⟨hV,far,floor,_⟩ := D.simultaneousCut y
      ((le_max_left D.productRadius K.late.R).trans_lt (RR.trans_lt hy))
    exact rest_mass_actual_original_H_produces_Komar_harmonic_lens H D.orientation L D.a D.a0 D.m
      D.electric D.magnetic D.potentialsStationary D.A D.preMetric D.preFaraday D.preElectric D.preMagnetic
      K.p y τ exactCut hV far floor (fun q hq=>D.ambientOrientation _ hV q hq)
  exact rest_mass_actual_original_Komar_whole_same_harmonic_tail
    D.A.toPhysicalChart L D.orientation D.electric D.magnetic D.dElectric D.dMagnetic rank
    K.p τ D.a⁻¹ R (inv_pos.mpr D.a0) tar lenses

#print axioms RestMassActualOneGraphNativeADMBook.same_original_closed_Komar
end
end EMClassification.Tod3.RestHarmonic
