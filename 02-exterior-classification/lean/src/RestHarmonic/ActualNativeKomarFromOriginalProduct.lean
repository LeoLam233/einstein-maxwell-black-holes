import integration_tod3.RestActualNativeSectionKomarBook
import integration_tod3.RestActualNativeSectionRankFromOriginalProduct

/-! One actual original stationary product produces the complete
native oriented Komar book. No separate global section, frame
rank, spatial signed atlas or Maxwell system is substituted. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {A : ActualSpatialMetricAtlas Y}

def restMassActualKomarBookFromSameOriginalProduct
    (s : ℝ×Y≃H.actualOutsideOpen)
    (sC : ContMDiff (RModel.prod CutModel) STModel ∞ s)
    (iC : ContMDiff STModel (RModel.prod CutModel) ∞ s.symm)
    (flow : ∀ t q,(s (t,q)).val=H.flow.eval t (s (0,q)).val)
    (cC : ∀ p,ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p) (A.chart p).source)
    (bC : ∀ p,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (o : ActualOrientationOn H.outside) (a b : M→ℝ)
    (ha : ∀ y∈H.outside,HasMFDerivAt STModel RModel a y (H.F y (H.T y)))
    (hb : ∀ y∈H.outside,HasMFDerivAt STModel RModel b y (actualOrientedDual o H.g H.F y (H.T y))) :
    RestActualSpatialClosedOrientedTwo A :=
  (restMassActualNativeSectionFromOriginalProduct s sC bC).originalCorrectedKomarBook o a b ha hb
    (rest_mass_actual_native_section_rank_from_smooth_original_product s sC iC flow cC bC)

#print axioms restMassActualKomarBookFromSameOriginalProduct
end
end EMClassification.Tod3.RestHarmonic
