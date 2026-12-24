import GEODESIC_ACTUAL_WRITTEN_SPRAY_REGULARITY
import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4

open Set Filter
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
open GeodesicPath

abbrev GeneratorTransportState := GeodesicState × SpaceTimeModel

def generatorTransportVector (G : Cov2) (x : GeneratorTransportState) :
    GeneratorTransportState :=
  (geodesicField G x.1,-chartGamma G x.1.1 x.1.2 x.2)

theorem generator_transport_vector_rest
    (G : Cov2) (z k : SpaceTimeModel) :
    generatorTransportVector G ((z,0),k) = 0 := by
  unfold generatorTransportVector
  rw [geodesicField_zero]
  change ((0 : GeodesicState),-chartGamma G z 0 k) = (0,0)
  simp only [map_zero,zero_apply,neg_zero]

theorem generator_transport_vector_smooth
    {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel 1 M]
    (g : MetricField M) (hg : SmoothTwoTensor g) (hL : LorentzSignature g) (p : M) :
    ContDiffOn ℝ ∞ (generatorTransportVector (coordTensor g p))
      {x : GeneratorTransportState | x.1.1 ∈ (extChartAt STModel p).target} := by
  let O := (extChartAt STModel p).target
  let U := {x : GeneratorTransportState | x.1.1 ∈ O}
  have hΓ := actualChartGamma_smooth g hg hL p
  have hp : MapsTo (fun x : GeneratorTransportState => x.1.1) U O := fun _ h => h
  have hV : MapsTo (fun x : GeneratorTransportState => x.1) U
      ((Prod.fst : GeodesicState → SpaceTimeModel) ⁻¹' O) := fun _ h => h
  exact ((actualWrittenGeodesicField_contDiffOn g hg hL p).comp
      contDiff_fst.contDiffOn hV).prodMk
    ((((hΓ.comp contDiff_fst.fst.contDiffOn hp).clm_apply
      contDiff_fst.snd.contDiffOn).clm_apply contDiff_snd.contDiffOn).neg)

end
end EMClassification
#print axioms EMClassification.generator_transport_vector_rest
#print axioms EMClassification.generator_transport_vector_smooth