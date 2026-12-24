import TOD4_LORENTZ_HODGE_SQUARE_R6
import TOD4_ACTUAL_DUAL_CHART_R6
import TOD4_CARTAN_TWO_R3

/-! The square of the same actual exterior Hodge dual, in every
written chart. The frame comes from the original pointwise Lorentz
signature, not from a condition that the stationary T is timelike. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology BigOperators
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

theorem actualWrittenLorentz_frame (g : MetricField M) (hL : LorentzSignature g)
    (p : M) {z : SpaceTimeModel} (hz : z ∈ (extChartAt STModel p).target) :
    ∃ J : FourMatrix, IsUnit J.det ∧ coordTensor g p z = J.transpose * ηLorentzFour * J := by
  let y := (extChartAt STModel p).symm z
  let J := mfderiv STModel STModel (extChartAt STModel p).symm z
  obtain ⟨A,hA⟩ := hL y
  let L : SpaceTimeModel →L[ℝ] SpaceTimeModel := A.toContinuousLinearMap.comp J
  have hbJ : Function.Bijective J := actualWrittenInverseDerivative_bijective p z hz
  let E := (LinearEquiv.ofBijective L.toLinearMap (A.bijective.comp hbJ)).toContinuousLinearEquiv
  let δ (i : Ix4) : ℝ := if i=0 then -1 else 1
  let D : Cov2 := fun _ => Matrix.diagonal δ
  have hη : ηLorentzFour = D z := by
    unfold ηLorentzFour Tod3.Recovery.mpChartDiagonal
    apply congrArg Matrix.diagonal
    funext i
    fin_cases i <;> norm_num [δ]
  refine ⟨fluxTransferMatrix L, ?_, ?_⟩
  · rw [fluxTransferMatrix_det]
    exact E.toLinearEquiv.isUnit_det'
  · rw [hη]
    ext i j
    rw [fluxTransferMatrix_pair,← chartB_axes (coordTensor g p) z i j,chartB_physical,hA,chartB_eval]
    simp only [D,Matrix.diagonal_apply,ite_mul,zero_mul]
    change -(L (eAxis i) 0 * L (eAxis j) 0) +
      (∑ a : Fin 3, L (eAxis i) a.succ * L (eAxis j) a.succ) = _
    simp [δ,Fin.sum_univ_succ]

theorem actualOrientedDual_twice_chart
    {D : Set M} (o : ActualOrientationOn D) (g F : MetricField M)
    (hLor : LorentzSignature g) (hAlt : IsAlternating F) (p : M)
    (z : SpaceTimeModel) (hz : z ∈ (extChartAt STModel p).target)
    (hd : (extChartAt STModel p).symm z ∈ D) (i j : Ix4) :
    coordTensor (actualOrientedDual o g (actualOrientedDual o g F)) p z i j =
      -coordTensor F p z i j := by
  let s := o.sign p z
  let B := actualOrientedDual o g F
  have hs : s = 1 ∨ s = -1 := o.sign_unit p z hz hd
  have he : coordTensor B p z =
      physicalPointDual (coordTensor g p z) (coordTensor F p z) s := by
    ext a b
    rw [physicalPointDual_eq_coord]
    exact actualOrientedDual_chart_receipt o g F hLor p z hz hd a b
  have hw : coordTensor (actualOrientedDual o g B) p z =
      physicalPointDual (coordTensor g p z) (coordTensor B p z) s := by
    ext a b
    rw [physicalPointDual_eq_coord]
    exact actualOrientedDual_chart_receipt o g B hLor p z hz hd a b
  obtain ⟨J,hJ,hMet⟩ := actualWrittenLorentz_frame g hLor p hz
  have hSquare := physicalPointDual_square_in_real_frame (coordTensor g p z)
      (coordTensor F p z) J s hs hJ hMet (fun a b => coordTensor_skew F hAlt p z a b)
  rw [he,hSquare] at hw
  exact congrArg (fun C : FourMatrix => C i j) hw

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualWrittenLorentz_frame
#print axioms EMClassification.Tod4.actualOrientedDual_twice_chart