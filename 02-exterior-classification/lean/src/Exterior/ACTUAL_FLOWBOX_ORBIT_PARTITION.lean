import DOC_ACTUAL_FLOWBOX_ORBIT_ATLAS_R2
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Set
open scoped Manifold ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualOrbitSmoothPartition
    (H : ClassificationInput (M:=M) (S:=S)) :
    let Q := OrbitSpace H.flow H.outside
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    ∃ f : SmoothPartitionOfUnity Q CutModel Q univ,
      f.IsSubordinate (fun q => (H.actualOrbitPreferredChart q).source) := by
  let Q := OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let _ : T2Space Q := H.actualOutsideOrbitT2
  let _ : SecondCountableTopology Q := H.actualOutsideOrbitSecondCountable
  let _ : IsManifold CutModel ((⊤ : ENat) : WithTop ENat) Q := H.actualOrbitIsManifold
  let _ : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace (H := SpaceModel) (M := Q)
  let _ : SigmaCompactSpace Q := inferInstance
  exact SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source CutModel Q

end EMClassification

#print axioms EMClassification.ClassificationInput.actualOrbitSmoothPartition
