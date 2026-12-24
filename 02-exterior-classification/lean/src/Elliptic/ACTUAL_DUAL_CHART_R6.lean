import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2
import TOD4_ACTUAL_ORIENTATION_JACOBIAN_R3
import NULL_AREA_ACTUAL_VOLUME_NEGATIVE_R3

/-! Actual Hodge duals on the original exterior. The chart at the
physical point merely defines a candidate; an arbitrary actual chart
reads the identical tensor, including at zeros of Maxwell. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology BigOperators
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

theorem actualOrientationJacobian_matrix_eq_flux (J : SpaceTimeModel →L[ℝ] SpaceTimeModel) :
    writtenCoordMatrix J = fluxTransferMatrix J := by
  ext i j
  exact (fluxTransferMatrix_apply J i j).symm

theorem actualTensor_transition_pair (F : MetricField M)
    {p q y : M} (hp : y ∈ (extChartAt STModel p).source)
    (hq : y ∈ (extChartAt STModel q).source) (u v : SpaceTimeModel) :
    let z := extChartAt STModel p y
    let z' := extChartAt STModel q y
    let L := actualTransitionJacobian p q y
    chartB (coordTensor F q) z' (L u) (L v) = chartB (coordTensor F p) z u v := by
  let e := extChartAt STModel p
  let f := extChartAt STModel q
  let V := mfderiv STModel STModel e.symm (e y)
  have hL (w : SpaceTimeModel) :
      mfderiv STModel STModel f.symm (f y) (actualTransitionJacobian p q y w) = V w := by
    rw [actualTransitionJacobian_eval hp hq]
    exact physicalTangent_chart_right_inverse_at_source q y hq (V w)
  dsimp only
  rw [chartB_physical,chartB_physical]
  change F (f.symm (f y)) (mfderiv STModel STModel f.symm (f y)
      (actualTransitionJacobian p q y u))
      (mfderiv STModel STModel f.symm (f y) (actualTransitionJacobian p q y v)) =
    F (e.symm (e y)) (V u) (V v)
  rw [hL u,hL v,f.left_inv hq,e.left_inv hp]

theorem actualTensor_transition_matrix (F : MetricField M)
    {p q y : M} (hp : y ∈ (extChartAt STModel p).source)
    (hq : y ∈ (extChartAt STModel q).source) :
    let z := extChartAt STModel p y
    let z' := extChartAt STModel q y
    let J := fluxTransferMatrix (actualTransitionJacobian p q y)
    coordTensor F p z = J.transpose * coordTensor F q z' * J := by
  dsimp only
  ext i j
  rw [fluxTransferMatrix_pair,← chartB_axes (coordTensor F p) (extChartAt STModel p y) i j]
  exact (actualTensor_transition_pair F hp hq (eAxis i) (eAxis j)).symm

theorem actualPointDual_transition (g F : MetricField M) (hLor : LorentzSignature g)
    {D : Set M} (o : ActualOrientationOn D)
    {p q y : M} (hd : y ∈ D) (hp : y ∈ (extChartAt STModel p).source)
    (hq : y ∈ (extChartAt STModel q).source) :
    let z := extChartAt STModel p y
    let z' := extChartAt STModel q y
    let J := fluxTransferMatrix (actualTransitionJacobian p q y)
    physicalPointDual (coordTensor g p z) (coordTensor F p z) (o.sign p z) =
      J.transpose * physicalPointDual (coordTensor g q z') (coordTensor F q z')
        (o.sign q z') * J := by
  let e := extChartAt STModel p
  let f := extChartAt STModel q
  let L := actualTransitionJacobian p q y
  let J := fluxTransferMatrix L
  have hz : e y ∈ e.target := e.map_source hp
  have hz' : f y ∈ f.target := f.map_source hq
  have ha := o.sign_unit p (e y) hz ((e.left_inv hp).symm ▸ hd)
  have hb := o.sign_unit q (f y) hz' ((f.left_inv hq).symm ▸ hd)
  have h := o.transitions p q y hd hp hq
  change 0 < o.sign p (e y) * o.sign q (f y) * (writtenCoordMatrix L).det at h
  rw [actualOrientationJacobian_matrix_eq_flux] at h
  exact physicalPointDual_covariant _ _ _ _ J _ _ ha hb
    (actualWritten_lorentz_det_negative g hLor q hz')
    (actualWritten_lorentz_det_negative g hLor p hz)
    (actualTensor_transition_matrix g hp hq)
    (actualTensor_transition_matrix F hp hq) h

def actualOrientedDual {D : Set M} (o : ActualOrientationOn D) (g F : MetricField M) :
    MetricField M := fun y =>
  let e := extChartAt STModel y
  let z := e y
  let V : TVec y →L[ℝ] SpaceTimeModel := mfderiv STModel STModel e y
  let B := physicalPointDual (coordTensor g y z) (coordTensor F y z) (o.sign y z)
  ∑ i : Ix4, ∑ j : Ix4, B i j • ((axisRead i).comp V).smulRight ((axisRead j).comp V)

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in
theorem actualOrientedDual_eval {D : Set M} (o : ActualOrientationOn D)
    (g F : MetricField M) (y : M) (u v : TVec y) :
    let e := extChartAt STModel y
    let z := e y
    let V : TVec y →L[ℝ] SpaceTimeModel := mfderiv STModel STModel e y
    let B := physicalPointDual (coordTensor g y z) (coordTensor F y z) (o.sign y z)
    actualOrientedDual o g F y u v = chartB (fun _ => B) z (V u) (V v) := by
  dsimp only
  rw [chartB_eval]
  simp only [actualOrientedDual, sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  rfl

theorem actualOrientedDual_chart_receipt {D : Set M} (o : ActualOrientationOn D)
    (g F : MetricField M) (hLor : LorentzSignature g) (p : M) (z : SpaceTimeModel)
    (hz : z ∈ (extChartAt STModel p).target)
    (hd : (extChartAt STModel p).symm z ∈ D) (i j : Ix4) :
    coordTensor (actualOrientedDual o g F) p z i j =
      o.sign p z * hodgeTwo (coordTensor g p) (coordTensor F p) z i j := by
  let e := extChartAt STModel p
  let y := e.symm z
  have hp : y ∈ e.source := e.map_target hz
  have hq : y ∈ (extChartAt STModel y).source := mem_extChartAt_source y
  have hy : e y = z := e.right_inv hz
  have hJ (w : SpaceTimeModel) :
      actualTransitionJacobian p y y w =
        mfderiv STModel STModel (extChartAt STModel y) y
          (mfderiv STModel STModel e.symm z w) := by
    rw [actualTransitionJacobian_eval hp hq]
    rw [hy]
  let q := extChartAt STModel y y
  let B := physicalPointDual (coordTensor g y q) (coordTensor F y q) (o.sign y q)
  let L := actualTransitionJacobian p y y
  let Bc : Cov2 := fun _ => B
  have hB := congrArg (fun P : FourMatrix => P i j) (actualPointDual_transition g F hLor o hd hp hq)
  change physicalPointDual (coordTensor g p (e y)) (coordTensor F p (e y)) (o.sign p (e y)) i j =
    ((fluxTransferMatrix L).transpose * Bc q * (fluxTransferMatrix L)) i j at hB
  have hFo : physicalPointDual (coordTensor g p z) (coordTensor F p z) (o.sign p z) i j =
    ((fluxTransferMatrix L).transpose * Bc q * (fluxTransferMatrix L)) i j := by rwa [hy] at hB
  have hRead := fluxTransferMatrix_pair Bc q L i j
  have hPoint := physicalPointDual_eq_coord (coordTensor g p) (coordTensor F p) z (o.sign p z) i j
  change actualOrientedDual o g F y (mfderiv STModel STModel e.symm z (eAxis i))
    (mfderiv STModel STModel e.symm z (eAxis j)) = _
  calc
    _ = chartB Bc q
      (mfderiv STModel STModel (extChartAt STModel y) y (mfderiv STModel STModel e.symm z (eAxis i)))
      (mfderiv STModel STModel (extChartAt STModel y) y (mfderiv STModel STModel e.symm z (eAxis j))) :=
      actualOrientedDual_eval o g F y _ _
    _ = chartB Bc q (L (eAxis i)) (L (eAxis j)) :=
      congrArg₂ (fun u v : SpaceTimeModel => chartB Bc q u v) (hJ (eAxis i)).symm (hJ (eAxis j)).symm
    _ = _ := hRead.symm.trans (hFo.symm.trans hPoint)
theorem actualOrientedDual_on {D : Set M} (o : ActualOrientationOn D)
    (g F : MetricField M) (hLor : LorentzSignature g) :
    ActualDualOn D g F (actualOrientedDual o g F) :=
  ⟨o, actualOrientedDual_chart_receipt o g F hLor⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualTensor_transition_matrix
#print axioms EMClassification.Tod4.actualPointDual_transition
#print axioms EMClassification.Tod4.actualOrientedDual_on