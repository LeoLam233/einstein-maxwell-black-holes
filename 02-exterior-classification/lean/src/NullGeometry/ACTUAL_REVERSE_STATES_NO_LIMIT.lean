import TOD6_ACTUAL_STATIONARY_FLIGHT
import TOD6_ACTUAL_NO_LATE_INTERIOR_LIMIT
import TOD6_ACTUAL_HORIZON_LOWER_INSIDE
import TOD6_ACTUAL_TIMELIKE_FLIGHT_R2
import RAY_ACTUAL_REVERSE_TIME_FLIGHT

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The precise geometric obstruction to a bounded return-derivative
subsequence. When the true transported future initial states have
a timelike limit in the joint exponential box, their fixed backward
geodesic endpoints converge to an interior DOC point, contradicting
the actual proper stationary action. -/
theorem actual_stationary_reverse_states_no_limit (p q : M)
    {Op Oq : Set SpaceTimeModel} {zp zq : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) Op zp)
    (B : ActualChartIVP (coordTensor H.g q) Oq zq)
    (hp : Op ⊆ (extChartAt STModel p).target) (hq : Oq ⊆ (extChartAt STModel q).target)
    {s : ℝ} {u v : GeodesicState} (hu : (s,u) ∈ reverseDomain A)
    (hv : (s,v) ∈ reverseDomain B)
    (huH : (phaseOut p u).1 ∈ H.HplusClosed) (hvH : (phaseOut q v).1 ∈ H.HplusClosed)
    (huE : H.flightEnergy (phaseOut p u) < 0) (huT : H.flightDirection (phaseOut p u) < 0)
    (hvE : H.flightEnergy (phaseOut q v) < 0) (hvT : H.flightDirection (phaseOut q v) < 0)
    (huI : (phaseOut p (A.reverseAt (s,u))).1 ∈ chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hvI : (phaseOut q (B.reverseAt (s,v))).1 ∈ chronoFuture H.g H.timeDirection H.saturatedEnd)
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    {f : ℕ → GeodesicState}
    (hInit : ∀ᶠ n in atTop, phaseOut q (f n) = H.stationaryPhase (τ n) (phaseOut p u)) :
    ¬ Tendsto f atTop (𝓝 v) := by
  intro hlim
  let x := (phaseOut p (A.reverseAt (s,u))).1
  let y := (phaseOut q (B.reverseAt (s,v))).1
  have hArcU := reverseAt_flight A hu hp
  have hArcV := reverseAt_flight B hv hq
  have hx : x ∈ H.outside :=
    H.actual_horizon_chronological_lower_inside huH huI (hArcU.chronological_of_timelike_endpoint hu.1 huE huT)
  have hy : y ∈ H.outside :=
    H.actual_horizon_chronological_lower_inside hvH hvI (hArcV.chronological_of_timelike_endpoint hv.1 hvE hvT)
  have ht : Tendsto (fun n => (s,f n)) atTop (𝓝 (s,v)) :=
    tendsto_const_nhds.prodMk_nhds hlim
  have hd : ∀ᶠ n in atTop, (s,f n) ∈ reverseDomain B :=
    ht.eventually ((reverseDomain_open B).eventually_mem hv)
  have hEq : ∀ᶠ n in atTop, (phaseOut q (B.reverseAt (s,f n))).1 = H.flow.eval (τ n) x := by
    filter_upwards [hd,hInit] with n hn hni
    have hL := H.stationaryPhase_flight (τ n) hArcU
    rw [← hni] at hL
    exact congrArg Prod.fst ((reverseAt_flight B hn hq).left hL)
  obtain ⟨c,hc,hc₀,_⟩ := B.reverseAt_arc hv.1 hv.2
  have hyReg : (B.reverseAt (s,v)).1 ∈ (extChartAt STModel q).target := by
    rw [← hc₀]
    exact hq (hc 0 (left_mem_Icc.mpr hv.1.le)).1
  have hRev : Tendsto (fun n => (B.reverseAt (s,f n)).1) atTop (𝓝 ((B.reverseAt (s,v)).1)) :=
    continuous_fst.continuousAt.tendsto.comp ((B.reverseAt_smooth hv.1 hv.2).continuousAt.tendsto.comp ht)
  have hEnd : Tendsto (fun n => (phaseOut q (B.reverseAt (s,f n))).1) atTop (𝓝 y) :=
    ((continuousOn_extChartAt_symm q).continuousAt
      ((isOpen_extChartAt_target q).mem_nhds hyReg)).tendsto.comp hRev
  exact H.stationary_no_late_interior_limit ⟨x,hx⟩ hτ hy (hEnd.congr' hEq)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_stationary_reverse_states_no_limit
