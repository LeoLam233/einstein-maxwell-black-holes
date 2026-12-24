import integration_tod3.RecoveryActualPredevelopmentInversePhaseIsTheOriginalPhysicalMaxwellTensor
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic StationaryTransform StationaryRicci ChartCovariance
open scoped Topology Manifold Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_genuine_Faraday_and_Hodge_pair_after_any_constant_charge_phase_is_the_explicit_real_two_by_two_rotation_in_the_specified_original_orientation_not_an_existential_dual
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside) (θ:ℝ) (p:M)
    (z:SpaceTimeModel) (hz:z∈(extChartAt STModel p).target) (hd:(extChartAt STModel p).symm z∈H.outside):
    let E:=H.F
    let B:=actualOrientedDual o H.g E
    let F:=actualRecoveryUnrotateTensor E B (Real.cos θ) (-Real.sin θ)
    let D:=actualOrientedDual o H.g F
    (∀i j,coordTensor F p z i j=Real.cos θ*coordTensor E p z i j-Real.sin θ*coordTensor B p z i j) ∧
     ∀i j,coordTensor D p z i j=Real.sin θ*coordTensor E p z i j+Real.cos θ*coordTensor B p z i j:=by
  intro E B F D
  let G:=coordTensor H.g p
  let e:=coordTensor E p
  let b:=coordTensor B p
  let s:=o.sign p z
  have bj(i j:Ix4):physicalPointDual (G z) (e z) s i j=b z i j:=by
    rw [physicalPointDual_eq_coord G e z s i j]
    exact (actualOrientedDual_chart_receipt o H.g E H.lorentz p z hz hd i j).symm
  have ej(i j:Ix4):physicalPointDual (G z) (b z) s i j= -e z i j:=by
    rw [physicalPointDual_eq_coord G b z s i j]
    exact (actualOrientedDual_chart_receipt o H.g B H.lorentz p z hz hd i j).symm.trans
      (actualOrientedDual_twice_chart o H.g H.F H.lorentz H.F_alt p z hz hd i j)
  have row:coordTensor F p z=Real.cos θ • e z+(-Real.sin θ) • b z:=by ext i j;rfl
  refine ⟨?_,?_⟩
  · intro i j
    rw [row];change Real.cos θ*e z i j+(-Real.sin θ)*b z i j=Real.cos θ*e z i j-Real.sin θ*b z i j
    ring
  · intro i j
    rw [actualOrientedDual_chart_receipt o H.g F H.lorentz p z hz hd i j,←physicalPointDual_eq_coord,row,
      actual_recovery_signed_native_Hodge_is_linear_in_both_original_fields,bj,ej]
    ring
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_Faraday_and_Hodge_pair_after_any_constant_charge_phase_is_the_explicit_real_two_by_two_rotation_in_the_specified_original_orientation_not_an_existential_dual
