import RAY_ACTUAL_FLIGHT_R2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable {H : ClassificationInput (M:=M) (S:=S)}
    {c : ℝ → M × SpaceTimeModel} {s t : ℝ}

def flightEnergy (H : ClassificationInput (M:=M) (S:=S)) (z : M × SpaceTimeModel) : ℝ :=
  let B : ChartBilinear := H.g z.1
  B z.2 z.2

theorem GeoAt.energy_deriv (h : H.GeoAt c t) :
    HasDerivAt (fun r => H.flightEnergy (c r)) 0 t := by
  let p := (c t).1
  let G := coordTensor H.g p
  let z := phaseIn p ∘ c
  have hp : (c t).1 ∈ (extChartAt STModel p).source := mem_extChartAt_source p
  have hz : (z t).1 ∈ (extChartAt STModel p).target :=
    (extChartAt STModel p).map_source hp
  have ht := h.read p hp
  have hx : HasDerivAt (fun r => (z r).1) (z t).2 t :=
    (ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt t ht
  have hv : HasDerivAt (fun r => (z r).2) (-chartGamma G (z t).1 (z t).2 (z t).2) t := by
    rw [← chartGamma_geodesic]
    exact (ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt t ht
  have hB := actualMetricConnectionAt H.g H.g_smooth H.lorentz p (z t).1 hz
  let P := chartGamma G (z t).1 (z t).2 (z t).2
  let C := chartB G (z t).1
  have hd : HasDerivAt (fun r => chartB G (z r).1 (z r).2 (z r).2)
      (C (-P+P) (z t).2 + C (z t).2 (-P+P)) t := hB.pair_deriv hx rfl hv hv
  rw [neg_add_cancel,map_zero,zero_apply,map_zero,add_zero] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [h.cont.eventually ((isOpen_extChartAt_source p).eventually_mem hp)] with r hr
  exact (H.chartPair p hr (c r).2 (c r).2).symm

theorem energy_constant_on_flight (hc : ∀ r ∈ Icc (0:ℝ) s, H.GeoAt c r)
    (ht : t ∈ Icc (0:ℝ) s) :
    H.flightEnergy (c t) = H.flightEnergy (c s) := by
  let A := fun r => H.flightEnergy (c r)
  have hA (r : ℝ) (hr : r ∈ uIcc t s) : HasDerivAt A 0 r := by
    rw [uIcc_of_le ht.2] at hr
    exact (hc r ⟨ht.1.trans hr.1,hr.2⟩).energy_deriv
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hA
    (intervalIntegrable_const (c:=(0:ℝ)))
  rw [intervalIntegral.integral_zero] at he
  exact (sub_eq_zero.mp he.symm).symm

theorem Flight.energy_eq {u v : M × SpaceTimeModel} (h : H.Flight s u v) :
    H.flightEnergy u = H.flightEnergy v := by
  obtain ⟨hs,c,h₀,h₁,hc⟩ := h
  have hE := energy_constant_on_flight hc (left_mem_Icc.mpr hs)
  rwa [h₀,h₁] at hE

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.GeoAt.energy_deriv
#print axioms EMClassification.ClassificationInput.energy_constant_on_flight
#print axioms EMClassification.ClassificationInput.Flight.energy_eq
