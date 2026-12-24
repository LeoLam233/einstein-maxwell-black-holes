import TOD6_OTHER_END_ACTUAL_NATIVE_PAIRING_JET_PRICE_R4
import TOD6_OTHER_END_ACTUAL_WRITTEN_NORMALIZED_PAIRING
import TOD6_OTHER_END_ACTUAL_SAME_SIGNED_GERMS_FIRST_ORDER_SECTOR_R2
open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

/-- A directional derivative of the same written pressure is charged
only for the actual metric, the prescribed test vector and the actual
normalized conormal. No derivative of an independently chosen sign
continuation is used. -/
theorem other_end_actual_written_pressure_direction_from_same_three_native_jets
    (h : SpaceModel → Matrix Ix3 Ix3 ℝ) (I : SpaceModel → Matrix Ix3 Ix3 ℝ)
    (f : SpaceModel → ℝ) (U N : SpaceModel → SpaceModel) (x w : SpaceModel)
    (hPair : (otherEndWrittenInwardPairing I f U) =ᶠ[𝓝 x] (fun y => endMatrixPair (h y) (U y) (N y)))
    (hD : DifferentiableAt ℝ (otherEndWrittenInwardPairing I f U) x)
    (hh : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) x)
    (hU : ∀ i : Ix3, DifferentiableAt ℝ (fun y => U y i) x)
    (hN : ∀ j : Ix3, DifferentiableAt ℝ (fun y => N y j) x)
    (G P V G₁ P₁ V₁ : ℝ)
    (hb : ∀ i j, |h x i j| ≤ G) (hp : ∀ i : Ix3, |U x i| ≤ P) (hv : ∀ j : Ix3, |N x j| ≤ V)
    (hb₁ : ∀ i j, |fderiv ℝ (fun y => h y i j) x w| ≤ G₁)
    (hp₁ : ∀ i : Ix3, |fderiv ℝ (fun y => U y i) x w| ≤ P₁)
    (hv₁ : ∀ j : Ix3, |fderiv ℝ (fun y => N y j) x w| ≤ V₁) :
    |fderiv ℝ (otherEndWrittenInwardPairing I f U) x w| ≤ 9*(G₁*P*V+G*P₁*V+G*P*V₁) := by
  let r := normCutLine x w
  have hZ : r 0 = x := by simp [r,normCutLine]
  have hR : Tendsto r (𝓝 0) (𝓝 x) := by
    have h0 : normCutLine x w 0 = x := hZ
    simpa only [r,h0] using (normCutLine_jet x w).continuousAt.tendsto
  obtain ⟨a,hA,hBound⟩ := other_end_actual_cartesian_pairing_derivative_three_physical_prices
    (fun t => h (r t)) (fun t i => U (r t) i) (fun t j => N (r t) j) 0
    (fun i j => fderiv ℝ (fun y => h y i j) x w)
    (fun i => fderiv ℝ (fun y => U y i) x w)
    (fun j => fderiv ℝ (fun y => N y j) x w)
    (fun i j => norm_cut_line_derivative _ (x:=x) (A:=w) (hh i j))
    (fun i => norm_cut_line_derivative _ (x:=x) (A:=w) (hU i))
    (fun j => norm_cut_line_derivative _ (x:=x) (A:=w) (hN j))
    G P V G₁ P₁ V₁ (by simpa only [hZ] using hb)
    (by simpa only [hZ] using hp) (by simpa only [hZ] using hv) hb₁ hp₁ hv₁
  have hE : ((otherEndWrittenInwardPairing I f U) ∘ r) =ᶠ[𝓝 0]
        (fun s => ∑ i : Ix3, ∑ j : Ix3, h (r s) i j * U (r s) i * N (r s) j) :=
    (hR.eventually hPair).mono (fun _ hy => hy)
  have hRaw := norm_cut_line_derivative (otherEndWrittenInwardPairing I f U) (x:=x) (A:=w) hD
  have hDer := hRaw.deriv.symm.trans (hE.deriv_eq.trans hA.deriv)
  rwa [hDer]

end
end EMClassification
#print axioms EMClassification.other_end_actual_written_pressure_direction_from_same_three_native_jets
