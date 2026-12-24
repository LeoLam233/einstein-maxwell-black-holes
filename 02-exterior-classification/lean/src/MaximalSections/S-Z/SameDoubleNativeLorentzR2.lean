import TOD4_TOD5_GRAPH_ACTUAL_THE_UNCHANGED_TWO_INTERIORS_AND_THEIR_TRUE_TERMINAL_HALF_COLLARS_BUILD_ONE_CLOSED_SMOOTH_FILLING_ATLAS
import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_TEMPORAL_FILLED_STATIONARY_METRIC_PRODUCES_THE_SPATIAL_ATLAS_AND_L2_DENSITY_FOR_ITS_OWN_MAXIMAL_EQUATION
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Matrix MeasureTheory
open Tod3.SpinClifford Tod3.StationaryTransform
open scoped Topology ContDiff Manifold
noncomputable section

variable {B I E : Type*} [TopologicalSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : B→ℝ}

def ActualPhysicalDoubleChartCover.repackNativeChart
    (C : ActualPhysicalDoubleChartCover d I E) (L : E≃L[ℝ]SpaceModel) (i : I) :
    OpenPartialHomeomorph (ActualFillingDouble d) SpaceModel :=
  (C.chart i).trans L.toHomeomorph.toOpenPartialHomeomorph

theorem ActualPhysicalDoubleChartCover.repackNativeChart_source
    (C : ActualPhysicalDoubleChartCover d I E) (L : E≃L[ℝ]SpaceModel) (i : I) :
    (C.repackNativeChart L i).source=(C.chart i).source := by
  ext z
  rw [repackNativeChart,OpenPartialHomeomorph.trans_source]
  exact ⟨fun h=>h.1,fun h=>⟨h,mem_univ _⟩⟩

theorem ActualPhysicalDoubleChartCover.repackNativeChart_target
    (C : ActualPhysicalDoubleChartCover d I E) (L : E≃L[ℝ]SpaceModel) (i : I) (z : SpaceModel) :
    z∈(C.repackNativeChart L i).target ↔ L.symm z∈(C.chart i).target := by
  rw [repackNativeChart,OpenPartialHomeomorph.trans_target]
  exact ⟨fun h=>h.2,fun h=>⟨mem_univ _,h⟩⟩

/-- Repack the actual signed atlas by one fixed linear equivalence.
Its points, overlap index and original local inverses are
unchanged. The native three-space coordinates are thus those
of the same real double, not an abstract compact replacement. -/
def ActualPhysicalDoubleChartCover.repackNative
    (C : ActualPhysicalDoubleChartCover d I E) (L : E≃L[ℝ]SpaceModel) :
    ActualPhysicalDoubleChartCover d I SpaceModel where
  chart := C.repackNativeChart L
  cover z := by
    obtain ⟨i,X⟩ := C.cover z
    exact ⟨i,by rwa [C.repackNativeChart_source L i]⟩
  transition i j := by
    let A := C.repackNativeChart L i
    let B := C.repackNativeChart L j
    let T := A.symm.trans B
    let U := (C.chart i).symm.trans (C.chart j)
    have maps : MapsTo L.symm T.source U.source := by
      intro y Y
      have Y' : y∈A.target ∧ A.symm y∈B.source := Y
      refine ⟨(C.repackNativeChart_target L i y).mp Y'.1,?_⟩
      have X : A.symm y∈(C.repackNativeChart L j).source := Y'.2
      rw [C.repackNativeChart_source L j] at X
      exact X
    have S := L.contDiff.comp_contDiffOn ((C.transition i j).comp L.symm.contDiff.contDiffOn maps)
    change ContDiffOn ℝ ∞ T T.source
    exact S.congr (fun _ _=>rfl)

/-- Frames are supplied in the genuine, already repacked
native charts. Covariance tests their actual transition and
their actual four-column stationary derivative. -/
structure ActualFillingIndexedNativeLorentzBook (C : ActualPhysicalDoubleChartCover d I SpaceModel) where
  metric : I→SpaceModel→Matrix Ix4 Ix4 ℝ
  smooth : ∀ i a b,ContDiffOn ℝ ∞ (fun x=>metric i x a b) (C.chart i).target
  negative : ∀ i y,y∈(C.chart i).target→(metric i y).det<0
  symmetric : ∀ i y,y∈(C.chart i).target→(metric i y).transpose=metric i y
  temporal : ∀ i y,y∈(C.chart i).target→((metric i y)⁻¹) 0 0<0
  covariance : ∀ i j x,x∈(C.chart i).source∩(C.chart j).source→
    let J := actualSpatialJacobian (fun y=>C.chart j ((C.chart i).symm y)) (C.chart i x)
    let P := actualFillingStationaryBlock J
    metric i (C.chart i x)=P.transpose*metric j (C.chart j x)*P

/-- The same signed double atlas registers a time-invariant
metric and the actual time-zero spatial reference measure.
Each centered chart uses one of the very same original
coordinate rooms and its actual metric slots. -/
def ActualFillingIndexedNativeLorentzBook.asCenteredStationaryCoordinateBook
    {C : ActualPhysicalDoubleChartCover d I SpaceModel} (W : ActualFillingIndexedNativeLorentzBook C) :
    ActualFillingTimeInvariantMetricCoordinateBook (ActualFillingDouble d) where
  chart x := C.chart (C.index d x)
  at_source x := Classical.choose_spec (C.cover x)
  chart_change p q x X := by
    let i := C.index d p
    let j := C.index d q
    let T := (C.chart i).symm.trans (C.chart j)
    have A : x∈(C.chart i).source := X.1
    have D : x∈(C.chart j).source := X.2
    have P : C.chart i x∈T.source := by
      change C.chart i x∈((C.chart i).symm.trans (C.chart j)).source
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨(C.chart i).map_source A,?_⟩
      change (C.chart i).symm (C.chart i x)∈(C.chart j).source
      rw [(C.chart i).left_inv A]
      exact D
    exact (C.transition i j).contDiffAt (T.open_source.mem_nhds P)
  metric x := W.metric (C.index d x)
  smooth x a b := W.smooth (C.index d x) a b
  negative x y := W.negative (C.index d x) y
  symmetric x y := W.symmetric (C.index d x) y
  temporal x y := W.temporal (C.index d x) y
  covariance p q x X := W.covariance (C.index d p) (C.index d q) x X

theorem ActualFillingIndexedNativeLorentzBook.the_same_signed_double_metric_uses_the_actual_smooth_native_manifold_charts
    {C : ActualPhysicalDoubleChartCover d I SpaceModel} (W : ActualFillingIndexedNativeLorentzBook C) :
    let _ : ChartedSpace SpaceModel (ActualFillingDouble d) := C.sameChartedSpace d
    let A := W.asCenteredStationaryCoordinateBook.ownSpatialAtlas
    IsManifold CutModel ∞ (ActualFillingDouble d) ∧
      (∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source) ∧
      (∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target) := by
  let _ : ChartedSpace SpaceModel (ActualFillingDouble d) := C.sameChartedSpace d
  let _ : IsManifold CutModel ∞ (ActualFillingDouble d) := C.sameDoubleIsManifold d
  refine ⟨inferInstance,?_,?_⟩
  · intro p
    exact contMDiffOn_chart (I:=CutModel) (n:=∞) (x:=p)
  · intro p
    exact contMDiffOn_chart_symm (I:=CutModel) (n:=∞) (x:=p)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.ActualPhysicalDoubleChartCover.repackNative
#print axioms EMClassification.Tod4.ActualFillingIndexedNativeLorentzBook.asCenteredStationaryCoordinateBook
#print axioms EMClassification.Tod4.ActualFillingIndexedNativeLorentzBook.the_same_signed_double_metric_uses_the_actual_smooth_native_manifold_charts
