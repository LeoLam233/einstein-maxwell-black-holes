import integration_tod3.RestActualOriginalHarmonicTailAmbientGerms
import integration_tod3.RestActualHarmonicSpatialPDE

/-! The original-H harmonic lens with its true time cut. This is the
native corrected Komar input: metric equality is a germ, Maxwell and
both potentials are the original fields at its center, and the same
physical spatial section is retained. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_actual_original_H_produces_Komar_harmonic_lens
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    {B : ActualSpatialMetricAtlas Y} (L : RestActualNativeSection B H.outside)
    (a : ℝ) (a0 : 0<a) (v : SpaceModel) (u w : M→ℝ)
    (stat : ∀ y∈H.outside,∀ t : ℝ,u (H.flow.eval t y)=u y ∧ w (H.flow.eval t y)=w y)
    {O V : Set SpaceTimeModel} {P : RestActualOriginalStationaryFields O}
    (A : RestActualSolvedHarmonicShear P V)
    (Pg : P.g=H.normActualSamePhysicalPreharmonicRestMetric a a0 v)
    (PF : P.F=H.normActualSamePhysicalPreharmonicRestFaraday a a0 v)
    (Pu : P.a=H.normOriginalSameRestPotential u a a0 v)
    (Pw : P.b=H.normOriginalSameRestPotential w a a0 v)
    (p : Y) (y : SpaceModel) (τ : ℝ)
    (cut : L.lift ∘ (B.chart p).symm=ᶠ[𝓝 y]
      (fun b=>restMassActualOriginalHarmonicTailPoint H a a0 v A.inverseChart
        (restTimeWrittenSlice τ b)))
    (hx : restTimeWrittenSlice τ y∈V)
    (far : H.R<‖(normOriginalTailFrame.symm ((normOriginalRestActualFourFrame a a0 v).symm
      (A.inverseChart (restTimeWrittenSlice τ y)))).2‖)
    (floor : H.TailFloor (normOriginalTailFrame.symm ((normOriginalRestActualFourFrame a a0 v).symm
      (A.inverseChart (restTimeWrittenSlice τ y)))).2)
    (sign : ∀ q : M,restMassActualOriginalHarmonicTailPoint H a a0 v A.inverseChart
      (restTimeWrittenSlice τ y)∈(extChartAt STModel q).source →
      P.σ=H.normTailActualTransferSign o q ((normOriginalRestActualFourFrame a a0 v).symm
        (A.inverseChart (restTimeWrittenSlice τ y)))*restMassActualDetOrientation
        (fluxTransferMatrix (normOriginalRestActualFourFrame a a0 v).symm.toContinuousLinearMap).det) :
    Nonempty (RestMassActualHarmonicKomarLens A.toPhysicalChart L o u w p y τ a⁻¹) := by
  let x := restTimeWrittenSlice τ y
  let q := restMassActualOriginalHarmonicTailPoint H a a0 v A.inverseChart x
  let f := restMassActualOriginalHarmonicTailWrittenMap H a a0 v A.inverseChart q
  have src : q∈(extChartAt STModel q).source := mem_extChartAt_source q
  obtain ⟨U,op,hxU,hUV,fS,ft,Udata⟩ :=
    rest_mass_actual_harmonic_tail_has_written_window H a a0 v A q x hx far src
  have Go (z : SpaceTimeModel) (hz : z∈U) :=
    (rest_mass_actual_original_harmonic_tail_native_lens_fields H a a0 v A q z
      (hUV hz) (Udata z hz).1 (Udata z hz).2.1).2.2.2
  have Sg := rest_mass_actual_harmonic_tail_ambient_sign_from_original H o a a0 v A q x hx far floor src (sign q src)
  have sec : L.lift ∘ (B.chart p).symm=ᶠ[𝓝 y]
      (fun b=>(extChartAt STModel q).symm (f (restTimeWrittenSlice τ b))) := by
    have e := (rest_true_time_slice_continuous τ).continuousAt.eventually (op.eventually_mem hxU)
    filter_upwards [cut,e] with b hb hbU
    have hsrc := (Udata _ hbU).2.1
    exact hb.trans ((extChartAt STModel q).left_inv hsrc).symm
  have Gm : A.toPhysicalChart.metric=ᶠ[𝓝 x]actualCoordinatePull f (coordTensor H.g q) := by
    filter_upwards [op.eventually_mem hxU] with z hz
    rw [A.physical_chart_is_literal.1,Pg]
    have E := Go z hz H.g H.metric_stationary
    exact E
  have Fm : A.toPhysicalChart.faraday x=actualCoordinatePull f (coordTensor H.F q) x := by
    rw [A.physical_chart_is_literal.2.1,PF]
    have E := Go x hxU H.F H.field_stationary
    exact E
  have ue : A.toPhysicalChart.electric x=a⁻¹*u ((extChartAt STModel q).symm (f x)) := by
    rw [A.physical_chart_is_literal.2.2.1,Pu]
    exact (rest_mass_actual_original_harmonic_tail_reads_same_shifted_germ_scalars H u
      (fun t ht s=>(stat t ht s).1) a a0 v A.inverseChart x far).trans
      (congrArg (fun p=>a⁻¹*u p) ((extChartAt STModel q).left_inv src).symm)
  have we : A.toPhysicalChart.magnetic x=a⁻¹*w ((extChartAt STModel q).symm (f x)) := by
    rw [A.physical_chart_is_literal.2.2.2.1,Pw]
    exact (rest_mass_actual_original_harmonic_tail_reads_same_shifted_germ_scalars H w
      (fun t ht s=>(stat t ht s).2) a a0 v A.inverseChart x far).trans
      (congrArg (fun p=>a⁻¹*w p) ((extChartAt STModel q).left_inv src).symm)
  exact ⟨{
    q := q
    f := f
    window := U
    openW := op
    smooth := fS
    maps := ft
    near := hxU
    time := fun z hz=>(Udata z hz).2.2
    sign := Sg
    sectionMatch := sec
    metricMatch := Gm
    fieldMatch := Fm
    electricMatch := ue
    magneticMatch := we }⟩

#print axioms rest_mass_actual_original_H_produces_Komar_harmonic_lens
end
end EMClassification.Tod3.RestHarmonic
