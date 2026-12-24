import integration_tod3.RestActualNativeADMBookFullWindows
import integration_tod3.RestActualNativeKomarFromOriginalProduct

/-! The signs of the actual oriented ADM atlas are square-one,
including when one or both electromagnetic charges vanish. This is
an immediate consequence of the spacetime orientation and the real
normal-plus-spatial frame rank on the same reference section. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem RestMassActualOneGraphNativeADMBook.actual_original_spatial_orientation_unit
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
    {D : RestActualOriginalPhysicalEndReceipt H τ} {u : OrbitSpace H.flow H.outside→ℝ}
    {e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K : RestMassActualOneGraphNativeADMBook H τ D u e) :
    ∃ B : RestActualSpatialClosedOrientedTwo K.atlas,
      (∀ q y,y∈(K.atlas.chart q).target→B.sign q y*B.sign q y=1) ∧
      (∀ q y,y∈(K.atlas.chart q).target→∀ i j,K.atlas.metric q y i j=K.atlas.metric q y j i) ∧
      RestMassAtlasMetricPositive K.atlas := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside) := H.actualOrbitIsManifold
  let L : RestActualNativeSection K.atlas H.outside :=
    restMassActualNativeSectionFromOriginalProduct D.product D.productSmooth K.smoothCharts.2
  have rank (q : OrbitSpace H.flow H.outside) (y : SpaceModel) (hy : y∈(K.atlas.chart q).target) :
      let w := L.lift ∘ (K.atlas.chart q).symm
      (restMassActualNativeSectionAmbientFrame H w (w y) y).det≠0 :=
    rest_mass_actual_native_section_rank_from_smooth_original_product D.product
      D.productSmooth D.productInverseSmooth D.flow K.smoothCharts.1 K.smoothCharts.2 q y hy
  let B := (L.originalCorrectedKomarBook D.orientation D.electric D.magnetic D.dElectric D.dMagnetic rank).scale D.a⁻¹
  refine ⟨B,?_,?_,rest_mass_actual_original_atlas_metric_positive_produced K.atlas K.N K.Q K.foliation⟩
  · intro q y hy
    let w := L.lift ∘ (K.atlas.chart q).symm
    let a := w y
    let b := extChartAt STModel a
    let s := D.orientation.sign a (b a)
    let d := restMassActualDetOrientation (restMassActualNativeSectionAmbientFrame H w a y).det
    have J : b a∈b.target := b.map_source (mem_extChartAt_source a)
    have hd : b.symm (b a)∈H.outside := by
      rw [b.left_inv (mem_extChartAt_source a)]
      exact L.image (mem_univ _)
    have sq : s*s=1 := by
      rcases D.orientation.sign_unit a (b a) J hd with h|h
      · change D.orientation.sign a (b a)*D.orientation.sign a (b a)=1
        rw [h,one_mul]
      · change D.orientation.sign a (b a)*D.orientation.sign a (b a)=1
        rw [h]
        norm_num
    have dd : d*d=1 := rest_mass_actual_det_orientation_squared (rank q y hy)
    change (s*d)*(s*d)=1
    calc
      _=(s*s)*(d*d) := by ring
      _=_ := by rw [sq,dd,mul_one]
  · intro q y hy i j
    exact (congrArg (fun W : Matrix Ix3 Ix3 ℝ=>W j i)
      ((K.foliation q).actual_induced_metric_symmetric y hy))

#print axioms RestMassActualOneGraphNativeADMBook.actual_original_spatial_orientation_unit
end
end EMClassification.Tod3.RestHarmonic
