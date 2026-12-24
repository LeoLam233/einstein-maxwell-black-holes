import integration_tod3.RestActualNativeADMBookSpinOrientation
import integration_tod3.SpinActualPreliftFromTrueOverlaps

/-! The spin problem uses the transformed horizontal metric, not the
old ADM spatial metric. The chart orientation is instead induced
directly by the original spacetime orientation and original product
flow. Thus changing the native spatial metric costs no spin orientation
assumption, even before producing a maximal metric or a Dirac field. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry RestHarmonic StationaryRicci ChartCovariance Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_spin_original_spacetime_orientation_on_every_native_horizontal_atlas
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p) (A.chart p).source) →
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p).symm (A.chart p).target) →
    ∃B:RestActualSpatialClosedOrientedTwo A,(∀q y,y∈(A.chart q).target→B.sign q y*B.sign q y=1) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside) := H.actualOrbitIsManifold
  intro cC bC
  let L : RestActualNativeSection A H.outside :=
    restMassActualNativeSectionFromOriginalProduct D.product D.productSmooth bC
  have rank (q : OrbitSpace H.flow H.outside) (y : SpaceModel) (hy : y∈(A.chart q).target) :
      let w := L.lift ∘ (A.chart q).symm
      (restMassActualNativeSectionAmbientFrame H w (w y) y).det≠0 :=
    rest_mass_actual_native_section_rank_from_smooth_original_product D.product
      D.productSmooth D.productInverseSmooth D.flow cC bC q y hy
  let B := (L.originalCorrectedKomarBook D.orientation D.electric D.magnetic D.dElectric D.dMagnetic rank).scale D.a⁻¹
  refine ⟨B,?_⟩
  · intro q y hy
    let w := L.lift ∘ (A.chart q).symm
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

theorem actual_spin_actual_original_orbit_metric_determines_its_physical_prelifts_on_all_good_pairs
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (sym:∀q y,y∈(A.chart q).target→∀i j,A.metric q y i j=A.metric q y j i)
    (pos:∀q y,y∈(A.chart q).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric q y) v)
    (smooth:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (good:∀p q,Nonempty (A.spinOverlap p q)→SimplyConnectedSpace (A.spinOverlap p q)) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p) (A.chart p).source) →
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p).symm (A.chart p).target) →
    ∃(o:RestActualSpatialClosedOrientedTwo A) (F:ActualC30RMarkedSpinPrelift A),
      (∀q y,y∈(A.chart q).target→ o.sign q y*o.sign q y=1) ∧
      ∀q y,F.coframe q y=actualPhysicalOrientedSpinCoframe (o.sign q y) (A.metric q y) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro cC bC
  obtain ⟨o,units⟩:=actual_spin_original_spacetime_orientation_on_every_native_horizontal_atlas H D A cC bC
  obtain ⟨F,frame⟩:=A.actual_oriented_prelift_from_true_good_overlaps o units sym pos smooth good
  exact ⟨o,F,units,frame⟩

#print axioms actual_spin_original_spacetime_orientation_on_every_native_horizontal_atlas
#print axioms actual_spin_actual_original_orbit_metric_determines_its_physical_prelifts_on_all_good_pairs
end
end EMClassification.Tod3.SpinClifford