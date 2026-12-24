import C30RTod5AtEachTruePositiveOldJetTheOriginalNonstationaryCurrentAndHeightSourceKeepTheExactMeasuredOperatorPricesOfTheirOwnPhysicalStateMaps

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "M4" => Matrix Ix4 Ix4 ℝ
local notation "J" => ActualGraphFullJet

/-- This open full-jet room is read from the *original* physical
event and metric, and contains precisely the positive-pressure
jets of the true native spacetime window. -/
def c30rTod5OriginalPositivePhysicalFullJetRoom (G:Cov2)(W:Set E):Set J:=
  {q|actualGraphNativeFullJetEvent q∈W ∧
      c30rTod5PhysicalStateOfTheOldFullJet G q∈c30rTod5PhysicalSlopeCurrentRoom}

theorem c30rTod5_the_actual_extreme_nonstationary_metric_pays_its_real_open_positive_jet_room_and_both_original_equation_fields_are_smooth_there
    (G:Cov2)(W:Set E)(Wo:IsOpen W)(gs:ContDiffOn ℝ ∞ G W):
    let O:=c30rTod5OriginalPositivePhysicalFullJetRoom G W;
    IsOpen O ∧
    (∀i:Ix4,ContDiffOn ℝ ∞ (actualGraphVerticalFrozenJetFlux G i) O) ∧
    ContDiffOn ℝ ∞ (actualGraphVerticalOriginalLowerSource G) O:=by
  intro O
  let L:=c30rTod5FullPhysicalEventCLM
  let Q:=c30rTod5FullPhysicalSlopeCLM
  let P:=c30rTod5PhysicalStateOfTheOldFullJet G
  let B:=L ⁻¹' W
  have Bo:IsOpen B:=Wo.preimage L.continuous
  have Pc:ContinuousOn P B:=
    (gs.continuousOn.comp L.continuous.continuousOn (fun _ h=>h)).prodMk Q.continuous.continuousOn
  obtain ⟨rO,_⟩:=c30rTod5_the_same_actual_matrix_slope_current_is_jointly_smooth_on_its_full_physical_pressure_room
  have o:IsOpen O:=by
    rw [_root_.isOpen_iff_mem_nhds]
    intro q hq
    have qB:q∈B:=hq.1
    have good:P q∈c30rTod5PhysicalSlopeCurrentRoom:=hq.2
    have C:=Pc.continuousAt (Bo.mem_nhds qB)
    exact inter_mem (Bo.mem_nhds qB) (C (rO.mem_nhds good))
  let O₀:Opens J:=⟨O,o⟩
  let row(i j:Ix4):M4→L[ℝ]ℝ:=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix4=>ℝ) j).comp
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix4=>Ix4→ℝ) i)
  have cell(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>G z i j) W:=
    (row i j).contDiff.comp_contDiffOn gs
  have both:=actualGraph_the_true_tilted_frozen_flux_and_lower_time_source_are_smooth_on_its_own_admissible_full_jet
    G {z|z∈W ∧ (G z).det<0} O₀ (fun i j=>(cell i j).mono (fun _ h=>h.1))
    (fun z hz=>hz.2) (fun q hq=>⟨hq.1,hq.2.1⟩) (fun q hq=>hq.2.2)
  exact ⟨o,both.1,both.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_extreme_nonstationary_metric_pays_its_real_open_positive_jet_room_and_both_original_equation_fields_are_smooth_there
