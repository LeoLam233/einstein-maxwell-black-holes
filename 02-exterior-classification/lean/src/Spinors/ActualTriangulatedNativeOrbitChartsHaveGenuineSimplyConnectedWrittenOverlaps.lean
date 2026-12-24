import integration_tod3.SpinActualFiniteStarMarkingProducesPhysicalGoodIntersectionsAndGenuineFaceSamples
import integration_tod3.SpinActualAnyOriginalHorizontalAtlasGetsItsUnitOrientationFromTheSameFourDimensionalDOC

namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter Tod4 SpinClifford RestHarmonic PairedGeometry
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000

def actualSpinWrittenMetricOverlapIsTheActualPhysicalOpenIntersection
    {M:Type*} [TopologicalSpace M] (A:ActualSpatialMetricAtlas M) (p q:M) :
    (A.spinOverlap p q)≃ₜ↥((A.chart p).source∩(A.chart q).source : Set M) where
  toFun y:=⟨(A.chart p).symm y.val,(A.chart p).map_target y.property.1,y.property.2⟩
  invFun x:=⟨A.chart p x.val,(A.chart p).map_source x.property.1,by
    change (A.chart p).symm (A.chart p x.val)∈(A.chart q).source
    rw [(A.chart p).left_inv x.property.1]
    exact x.property.2⟩
  left_inv y:=Subtype.ext ((A.chart p).right_inv y.property.1)
  right_inv x:=Subtype.ext ((A.chart p).left_inv x.property.1)
  continuous_toFun:=by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun y=>((A.chart p).symm.continuousAt y.property.1).comp continuous_subtype_val.continuousAt
  continuous_invFun:=by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun x=>((A.chart p).continuousAt x.property.1).comp continuous_subtype_val.continuousAt

theorem actual_spin_the_smooth_charts_registered_on_original_barycentric_stars_have_genuine_good_overlaps
    {M J:Type*} [TopologicalSpace M] [Fintype J] [DecidableEq J]
    (A:ActualSpatialMetricAtlas M) (K:Set (Finset J)) (e:M≃ₜactualSpinBarycentricUnderlying K)
    (label:M→J) (chart:∀p,(A.chart p).source=actualSpinPhysicalOpenStar K e {label p})
    (p q:M) (h:Nonempty (A.spinOverlap p q)) : SimplyConnectedSpace (A.spinOverlap p q) := by
  let F:=actualSpinWrittenMetricOverlapIsTheActualPhysicalOpenIntersection A p q
  let t:Finset J:={label p,label q}
  have st:(A.chart p).source∩(A.chart q).source=actualSpinPhysicalOpenStar K e t:=by
    rw [chart,chart];ext x;simp [actualSpinPhysicalOpenStar,t]
  obtain ⟨w⟩:=h
  have nn:(actualSpinPhysicalOpenStar K e t).Nonempty:=st ▸ ⟨(F w).val,(F w).property⟩
  have ct:ContractibleSpace (actualSpinPhysicalOpenStar K e t):=
    (actual_spin_barycentric_registration_makes_the_actual_physical_star_open_and_contractible K e t
      (Finset.insert_nonempty ..) nn).2.1
  let _ : ContractibleSpace ↥((A.chart p).source∩(A.chart q).source : Set M):=st.symm ▸ ct
  let _ : ContractibleSpace (A.spinOverlap p q):=F.contractibleSpace
  infer_instance

#print axioms actualSpinWrittenMetricOverlapIsTheActualPhysicalOpenIntersection
#print axioms actual_spin_the_smooth_charts_registered_on_original_barycentric_stars_have_genuine_good_overlaps
end
end EMClassification.Tod3.SpinObstruction