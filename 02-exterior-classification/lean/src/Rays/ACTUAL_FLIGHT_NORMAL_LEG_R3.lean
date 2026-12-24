import RAY_ACTUAL_FLIGHT_R2
import GEODESIC_ACTUAL_AFFINE_TIME_SCALE

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section
variable {H : ClassificationInput (M:=M) (S:=S)}

theorem phaseOut_scale_of_target (p : M) (z : GeodesicState) (r : ℝ)
    (hz : z.1 ∈ (extChartAt STModel p).target) :
    phaseOut p (geodesicStateScale r z) = phaseScale r (phaseOut p z) := by
  have hx : (phaseOut p z).1 ∈ (extChartAt STModel p).source :=
    (extChartAt STModel p).map_target hz
  rw [← phaseOut_in p (z := phaseScale r (phaseOut p z)) hx,
    phaseScale_read, phaseIn_out _ hz]

namespace NormalLeg

variable {x0 : H.outside} {x y : actualPathClassCover x0} (L : H.NormalLeg x0 x y)

theorem flight_scale {r : ℝ} (hr : 0 < r) :
    H.Flight r (phaseScale r⁻¹ L.srcPhase) (phaseScale r⁻¹ L.dstPhase) := by
  let a := fun t => geodesicStateScale r⁻¹ (L.arc (r⁻¹*t))
  have ha : TrueGeodesicArc L.D.G L.D.O a (Icc (0:ℝ) r) := by
    apply trueGeodesicArc_scale _ _ _ _ _ _ L.arc_true
    intro t ht
    exact ⟨mul_nonneg (inv_nonneg.mpr hr.le) ht.1, by
      calc
        r⁻¹ * t ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.mpr hr.le)
        _ = 1 := inv_mul_cancel₀ hr.ne'⟩
  refine ⟨hr.le,phaseOut L.D.center ∘ a,?_,?_,fun t ht => ?_⟩
  · have ht := L.D.sub ((ha 0 (left_mem_Icc.mpr hr.le)).1)
    change (L.arc (r⁻¹*0)).1 ∈ (extChartAt STModel L.D.center).target at ht
    change phaseOut L.D.center (geodesicStateScale r⁻¹ (L.arc (r⁻¹*0))) = _
    rw [phaseOut_scale_of_target _ _ _ ht, mul_zero, L.arc_zero]
    change phaseScale r⁻¹ (phaseOut L.D.center L.startState) = _
    rw [← L.srcPhase_eq, phaseOut_in _ (L.D.at_source L.src)]
  · have ht := L.D.sub ((ha r (right_mem_Icc.mpr hr.le)).1)
    change (L.arc (r⁻¹*r)).1 ∈ (extChartAt STModel L.D.center).target at ht
    change phaseOut L.D.center (geodesicStateScale r⁻¹ (L.arc (r⁻¹*r))) = _
    rw [phaseOut_scale_of_target _ _ _ ht, inv_mul_cancel₀ hr.ne', L.arc_one]
    change phaseScale r⁻¹ (phaseOut L.D.center L.stopState) = _
    rw [← L.dstPhase_eq, phaseOut_in _ (L.D.at_source L.dst)]
  · exact geoAt_out (L.D.sub (ha t ht).1) (ha t ht).2

end NormalLeg
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.phaseOut_scale_of_target
#print axioms EMClassification.ClassificationInput.NormalLeg.flight_scale
