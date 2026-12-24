import TOD6_OTHER_END_ACTUAL_WRITTEN_PAIRING_PRICE_FROM_JETS
open Filter
open scoped Topology
namespace EMClassification
noncomputable section

/-- Uniform decay price on the tangent directions of a true signed sheet. -/
theorem other_end_actual_written_pressure_first_price_from_same_tangent
    (h I : SpaceModel → Matrix Ix3 Ix3 ℝ)
    (f : SpaceModel → ℝ) (U N : SpaceModel → SpaceModel) (x w : SpaceModel)
    (hPair : (otherEndWrittenInwardPairing I f U) =ᶠ[𝓝 x]
      (fun y => endMatrixPair (h y) (U y) (N y)))
    (hD : DifferentiableAt ℝ (otherEndWrittenInwardPairing I f U) x)
    (hh : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) x)
    (hU : ∀ i : Ix3, DifferentiableAt ℝ (fun y => U y i) x)
    (hN : ∀ j : Ix3, DifferentiableAt ℝ (fun y => N y j) x)
    (A P V G D W : ℝ)
    (hb : ∀ i j, |h x i j| ≤ A) (hp : ∀ i : Ix3, |U x i| ≤ P)
    (hv : ∀ j : Ix3, |N x j| ≤ V)
    (hb' : ∀ i j, |fderiv ℝ (fun y => h y i j) x w| ≤ G*W*‖w‖)
    (hp' : ∀ i : Ix3, |fderiv ℝ (fun y => U y i) x w| ≤ D*W*‖w‖)
    (hv' : ∀ j : Ix3, |fderiv ℝ (fun y => N y j) x w| ≤ G*W*‖w‖) :
    |fderiv ℝ (otherEndWrittenInwardPairing I f U) x w| ≤
       (9*(G*P*V+A*D*V+A*P*G))*W*‖w‖ := by
  have hPrice := other_end_actual_written_pressure_direction_from_same_three_native_jets
    h I f U N x w hPair hD hh hU hN A P V (G*W*‖w‖) (D*W*‖w‖)
    (G*W*‖w‖) hb hp hv hb' hp' hv'
  exact hPrice.trans_eq (by ring)

end
end EMClassification
#print axioms EMClassification.other_end_actual_written_pressure_first_price_from_same_tangent
