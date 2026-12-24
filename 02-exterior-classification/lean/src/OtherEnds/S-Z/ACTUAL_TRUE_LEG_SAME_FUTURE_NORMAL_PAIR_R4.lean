import GEODESIC_ACTUAL_LIGHT_CHAIN
import GEODESIC_ACTUAL_NORMAL_ORIENTATION_R2
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {o : H.outside}

/-- Both true null end directions pair negatively with the same
actual future timelike normal. The spacelike sweep is not used as
a time direction, so the sign also applies to a spacelike T limit. -/
theorem other_end_actual_adjacent_true_legs_pair_negatively_with_same_future_normal
    {a q b : actualPathClassCover o} (L : H.NormalLeg o a q) (R : H.NormalLeg o q b)
    (n : TVec (H.coverPoint o q))
    (hn : FutureTimelike H.g H.timeDirection (H.coverPoint o q) n) :
    H.g (H.coverPoint o q) n L.k1 < 0 ∧ H.g (H.coverPoint o q) n R.k0 < 0 := by
  let p := H.coverPoint o q
  have hOne : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hZero : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hkL := L.arc_causal 1 hOne
  have hkR := R.arc_causal 0 hZero
  rw [L.arc_one] at hkL
  rw [R.arc_zero] at hkR
  have hTargetL := L.D.sub (L.D.B.point_mem L.dst_mem)
  have hTargetR := R.D.sub (R.D.B.point_mem R.src_mem)
  have htL : ChartTimelike L.D.G L.D.V (L.D.coord q) (chartForward L.D.center p n) := by
    apply (chartTimelike_iff H.g H.timeDirection L.D.center _ hTargetL _).mpr
    have h := L.D.base L.dst
    rw [h]
    change FutureTimelike H.g H.timeDirection p (chartBackward L.D.center p (chartForward L.D.center p n))
    rwa [chartBackward_forward L.D.center p (L.D.at_source L.dst)]
  have htR : ChartTimelike R.D.G R.D.V (R.D.coord q) (chartForward R.D.center p n) := by
    apply (chartTimelike_iff H.g H.timeDirection R.D.center _ hTargetR _).mpr
    have h := R.D.base R.src
    rw [h]
    change FutureTimelike H.g H.timeDirection p (chartBackward R.D.center p (chartForward R.D.center p n))
    rwa [chartBackward_forward R.D.center p (R.D.at_source R.src)]
  have hL := L.D.cone.future_pair (L.D.B.point_mem L.dst_mem) hkL htL
  have hR := R.D.cone.future_pair (R.D.B.point_mem R.src_mem) hkR htR
  change chartB (coordTensor H.g L.D.center) (extChartAt STModel L.D.center p)
    L.v1 (chartForward L.D.center p n) < 0 at hL
  change chartB (coordTensor H.g R.D.center) (extChartAt STModel R.D.center p)
    R.v0 (chartForward R.D.center p n) < 0 at hR
  rw [chartB_read_right H.g L.D.center p (L.D.at_source L.dst)] at hL
  rw [chartB_read_right H.g R.D.center p (R.D.at_source R.src)] at hR
  exact ⟨(actualMetric_symmetry H.g H.lorentz p n L.k1).trans_lt hL,
    (actualMetric_symmetry H.g H.lorentz p n R.k0).trans_lt hR⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_adjacent_true_legs_pair_negatively_with_same_future_normal
