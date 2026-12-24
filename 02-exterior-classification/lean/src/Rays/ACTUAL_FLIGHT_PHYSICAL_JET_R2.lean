import RAY_ACTUAL_PAST_TIME_JET
import GEODESIC_ACTUAL_LIFTED_RADIAL_PIECE_R2

open Set Filter Function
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

theorem GeoAt.physical_jet (h : H.GeoAt c t) :
    MDifferentiableAt RModel STModel (Prod.fst ∘ c) t ∧
      velocity (Prod.fst ∘ c) t = (c t).2 := by
  let p := (c t).1
  let Z := phaseIn p ∘ c
  let z : ℝ → SpaceTimeModel := Prod.fst ∘ Z
  let e := extChartAt STModel p
  have hp : (c t).1 ∈ e.source := mem_extChartAt_source p
  have hZ : HasDerivAt Z (geodesicField (coordTensor H.g p) (Z t)) t := h.read p hp
  have hz : HasDerivAt z (Z t).2 t :=
    (ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt t hZ
  have hx : z t ∈ e.target := e.map_source hp
  have hJ := inverseChart_velocity p hz hx
  have hEq : (Prod.fst ∘ c) =ᶠ[𝓝 t] e.symm ∘ z := by
    filter_upwards [h.cont.eventually ((isOpen_extChartAt_source p).eventually_mem hp)] with r hr
    exact (e.left_inv hr).symm
  refine ⟨hJ.1.congr_of_eventuallyEq hEq,?_⟩
  unfold velocity
  rw [hEq.mfderiv_eq (I:=RModel) (I':=STModel)]
  exact hJ.2.trans (chartBackward_forward p (c t).1 hp (c t).2)

def flightDirection (H : ClassificationInput (M:=M) (S:=S)) (z : M × SpaceTimeModel) : ℝ :=
  let B : ChartBilinear := H.g z.1
  B z.2 (H.timeDirection z.1)

theorem GeoAt.direction_continuous (h : H.GeoAt c t) :
    ContinuousAt (fun r => H.flightDirection (c r)) t := by
  let p := (c t).1
  let Z := phaseIn p ∘ c
  let e := extChartAt STModel p
  let V : SpaceTimeModel → SpaceTimeModel := fun x =>
    chartForward p (e.symm x) (H.timeDirection (e.symm x))
  have hp : (c t).1 ∈ e.source := mem_extChartAt_source p
  have hx : (Z t).1 ∈ e.target := e.map_source hp
  have hZ : ContinuousAt Z t := (h.read p hp).continuousAt
  have hV : ContinuousOn V e.target := H.direction_continuous p
  have hv : ContinuousAt (fun r => V (Z r).1) t :=
    (hV.continuousAt ((isOpen_extChartAt_target p).mem_nhds hx)).comp
      (f:=fun r => (Z r).1) hZ.fst
  have hg : ContinuousAt (fun r => chartB (coordTensor H.g p) (Z r).1) t :=
    ((actualChartB_smooth H.g H.g_smooth p).continuousOn.continuousAt
      ((isOpen_extChartAt_target p).mem_nhds hx)).comp (f:=fun r => (Z r).1) hZ.fst
  apply ((hg.clm_apply hZ.snd).clm_apply hv).congr
  filter_upwards [h.cont.eventually ((isOpen_extChartAt_source p).eventually_mem hp)] with r hr
  have hVread : V (Z r).1 = chartForward p (c r).1 (H.timeDirection (c r).1) := by
    have hleft : e.symm (e (c r).1) = (c r).1 := e.left_inv hr
    exact congrArg (fun x => chartForward p x (H.timeDirection x)) hleft
  rw [hVread]
  exact H.chartPair p hr (c r).2 (H.timeDirection (c r).1)

theorem Flight.rest (p : M) (hs : 0 ≤ s) : H.Flight s (p,0) (p,0) := by
  refine ⟨hs,fun _ => (p,0),rfl,rfl,?_⟩
  intro t _
  refine ⟨continuousAt_const,fun q _ => ?_⟩
  have hR : phaseIn q (p,0) = (extChartAt STModel q p,0) := by
    change (extChartAt STModel q p,chartForward q p 0) = _
    rw [map_zero]
  have hk : geodesicField (coordTensor H.g q) (phaseIn q (p,0)) = 0 := by
    rw [hR,geodesicField_zero]
  rw [hk]
  exact hasDerivAt_const t _

theorem geodesic_velocity_nonzero_on_flight (hc : ∀ r ∈ Icc (0:ℝ) s, H.GeoAt c r)
    (hs : (c s).2 ≠ 0) (ht : t ∈ Icc (0:ℝ) s) : (c t).2 ≠ 0 := by
  intro hz
  have h := subFlight_suffix hc ht
  have he : c t = ((c t).1,0) := Prod.ext rfl hz
  rw [he] at h
  have hEnd := (Flight.rest (H:=H) (c t).1 (sub_nonneg.mpr ht.2)).right h
  exact hs (congrArg Prod.snd hEnd).symm

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.GeoAt.physical_jet
#print axioms EMClassification.ClassificationInput.GeoAt.direction_continuous
#print axioms EMClassification.ClassificationInput.Flight.rest
#print axioms EMClassification.ClassificationInput.geodesic_velocity_nonzero_on_flight
