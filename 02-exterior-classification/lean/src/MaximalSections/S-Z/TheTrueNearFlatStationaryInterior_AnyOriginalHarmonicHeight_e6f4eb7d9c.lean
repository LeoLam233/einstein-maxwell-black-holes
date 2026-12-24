import C30RTod5OneGenuineNearFlatStationaryHarmonicFamilyGetsBothSmallCenterJetRatesOfTheSameMaximalHeightR5

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "Mat" => (Ix4→Ix4→ℝ)

def C30RTod5OneTrueCenteredHarmonicJetData (J L P H D ρ:ℝ)(L0:0≤L)
    (w:V→ℝ)(B:V→Mat)(d:ℝ) : Prop :=
    (0≤d ∧ d≤1) ∧
    LipschitzWith ⟨L,L0⟩ w ∧
    ContDiffOn ℝ ∞ w (ball (0:V) 4) ∧
    ContDiffOn ℝ ∞ B (ball (0:V) 4) ∧
    (∀x∈ball (0:V) 4,
      |w x|≤H*d ∧ Matrix.transpose (B x)=B x ∧
      ‖B x-(fun i j:Ix4=>originalRestFlatMetric i j)‖≤ρ ∧ ‖fderiv ℝ B x‖≤D*d ∧
      ‖actualGraphSpatialLiftSlope w x‖≤J ∧
      P≤c30rTod5OldStationaryMetricPressure (B x,actualGraphSpatialLiftSlope w x)) ∧
    (∀x∈ball (0:V) 4,∀y∈ball (0:V) 4,
      ‖B x-B y‖≤(D*d)*‖x-y‖ ∧
      ‖fderiv ℝ B x-fderiv ℝ B y‖≤(D*d)*‖x-y‖) ∧
    ∀x∈ball (0:V) 4,
      (∑i:Ix3,graphDir (endUnitAxis i)
        (fun y=>c30rTod5OldStationaryMetricFlux i (B y,actualGraphSpatialLiftSlope w y)) x)=0

/-- Apply the established uniform estimates to the single family of all
admissible physical readers. Now the constant precedes the actual selection of
a compact filling, a parameter, a center, and a solved graph. -/
theorem c30rTod5_the_same_uniform_harmonic_jet_constant_can_be_chosen_before_all_actual_stationary_cartesian_graphs
    (J L P H D:ℝ)(J0:0≤J)(L0:0≤L)(P0:0<P)(H0:0≤H)(D0:0≤D):
    ∃ρ>0,∃C≥0,∀(w:V→ℝ)(B:V→Mat)(d:ℝ),C30RTod5OneTrueCenteredHarmonicJetData J L P H D ρ L0 w B d→
      (∀i:Ix3,|graphDir (endUnitAxis i) w 0|≤C*d) ∧
      ∀i j:Ix3,|graphCoreHessian w 0 i j|≤C*d:=by
  obtain ⟨ρ,ρ0,solve⟩:=
    c30rTod5_the_same_genuine_stationary_harmonic_family_gets_its_true_small_centered_first_two_maximal_height_jets
      J L P H D J0 L0 P0 H0 D0
  let I:= {a:(V→ℝ)×(V→Mat)×ℝ//C30RTod5OneTrueCenteredHarmonicJetData J L P H D ρ L0 a.1 a.2.1 a.2.2}
  let w:=fun a:I=>a.val.1
  let B:=fun a:I=>a.val.2.1
  let d:=fun a:I=>a.val.2.2
  obtain ⟨C,C0,better⟩:=solve w B d
    (fun a=>a.property.1) (fun a=>a.property.2.1) (fun a=>a.property.2.2.1)
    (fun a=>a.property.2.2.2.1) (fun a=>a.property.2.2.2.2.1)
    (fun a=>a.property.2.2.2.2.2.1) (fun a=>a.property.2.2.2.2.2.2)
  exact ⟨ρ,ρ0,C,C0,fun h G e owns=>better ⟨(h,G,e),owns⟩⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_uniform_harmonic_jet_constant_can_be_chosen_before_all_actual_stationary_cartesian_graphs
