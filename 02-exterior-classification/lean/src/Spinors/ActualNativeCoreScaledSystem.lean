import integration_tod3.SpinActualNativeNormalizedH1Slots
import integration_tod3.SpinActualNativeMetricCompatibility

/-! Local strong-compactness uses the actual chart derivative of
q/(1+x), where the same real factor is constant on each chart.
The physical squared error is not enlarged by that normalization. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 SpinRegularization SpinWeak SpinCompactness
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

theorem actual_native_real_spin_slot_commutes_with_same_axis_derivative
    (q : SpaceModel→Spin) (x : SpaceModel) (i : Ix3) (a : SpinRealSlot)
    (Q : ∀ b,DifferentiableAt ℝ (fun y=>q y b) x) :
    normCutSpatialPartial (fun y=>readSpinRealSlot (q y) a) x i=
      readSpinRealSlot (actualNativeSpinPartial i q x) a := by
  rcases a with ⟨j,s⟩
  cases s
  · have H := Complex.reCLM.hasFDerivAt.comp x (Q j).hasFDerivAt
    change HasFDerivAt (fun y=>(q y j).re) _ x at H
    change fderiv ℝ (fun y=>(q y j).re) x (endUnitAxis i)=_
    rw [H.fderiv]
    rfl
  · have H := Complex.imCLM.hasFDerivAt.comp x (Q j).hasFDerivAt
    change HasFDerivAt (fun y=>(q y j).im) _ x at H
    change fderiv ℝ (fun y=>(q y j).im) x (endUnitAxis i)=_
    rw [H.fderiv]
    rfl

theorem actual_native_normCutSpatialPartial_const_mul
    (u : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3) (b : ℝ)
    (d : DifferentiableAt ℝ u x) :
    normCutSpatialPartial (fun y=>b*u y) x i=b*normCutSpatialPartial u x i := by
  have H : HasFDerivAt (fun y=>b*u y) _ x := d.hasFDerivAt.const_mul b
  unfold normCutSpatialPartial
  rw [H.fderiv]
  rfl

theorem actual_native_same_recentered_normalized_spinor_cube_system
    (h : SpatialCov2) (z : SpaceModel→Spin) (τ : SpaceModel→ℝ)
    (x : SpaceModel) (E : Tangent) (i : Ix3) (a : SpinRealSlot) (b : ℝ)
    (zd : ∀ j,DifferentiableAt ℝ (fun y=>z y j) x) (td : DifferentiableAt ℝ τ x) (tp : 0<τ x)
    (sy : ∀ j k,h x j k=h x k j)
    (po : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) :
    let q := fun y=>normalizedSpin (actualNativeRegSpinF z τ y) (z y)
    let qh := fun y=>b • q y
    let R := actualNativeNormalizedPlusJet h z τ x E
    normCutSpatialPartial (fun y=>readSpinRealSlot (qh y) a) x i=
      (∑ j : SpinRealSlot,readSpinRealSlot
        (actualNativePlusCoordinateLower h x E i (spinRealSlotTest j)) a*readSpinRealSlot (qh x) j)+
      readSpinRealSlot (actualNativePlusCoordinateError h x (fun j=>b • R j) i) a := by
  intro q qh R
  let F := actualNativeRegSpinF z τ
  have fp : 0<F x := source_f_positive (actual_sqSpin_nonneg _) tp
  have fd : DifferentiableAt ℝ F x := (actual_native_regularizer_differentiable z τ x zd td tp).1
  have Q (j : Fin 2) : DifferentiableAt ℝ (fun y=>q y j) x := by
    have C : DifferentiableAt ℝ (fun y=>(F y)⁻¹ • z y j) x := (fd.inv fp.ne').smul (zd j)
    simpa only [q,normalizedSpin,one_div,Pi.smul_apply,smul_eq_mul,Complex.real_smul,F] using C
  let aL := actualReadSpinRealSlotLinear a
  have D : DifferentiableAt ℝ (fun y=>readSpinRealSlot (q y) a) x := by
    rcases a with ⟨j,s⟩
    cases s
    · exact Complex.reCLM.differentiableAt.comp x (Q j)
    · exact Complex.imCLM.differentiableAt.comp x (Q j)
  have scale (y : SpaceModel) (j : SpinRealSlot) :
      readSpinRealSlot (qh y) j=b*readSpinRealSlot (q y) j :=
    map_smul (actualReadSpinRealSlotLinear j) b (q y)
  have eq := actual_native_normalized_plus_reads_true_coordinate_Dq h z τ x E i sy po
  change actualNativeSpinPartial i q x=actualNativePlusCoordinateLower h x E i (q x)+
    actualNativePlusCoordinateError h x R i at eq
  rw [show (fun y=>readSpinRealSlot (qh y) a)=(fun y=>b*readSpinRealSlot (q y) a)
      from funext (fun y=>scale y a),
    actual_native_normCutSpatialPartial_const_mul _ x i b D,
    actual_native_real_spin_slot_commutes_with_same_axis_derivative q x i a Q,eq]
  change b*aL (actualNativePlusCoordinateLower h x E i (q x)+actualNativePlusCoordinateError h x R i)=_
  rw [map_add,mul_add]
  change b*readSpinRealSlot (actualNativePlusCoordinateLower h x E i (q x)) a+
    b*readSpinRealSlot (actualNativePlusCoordinateError h x R i) a=_
  rw [actual_native_real_spin_endomorphism_matrix,actual_native_plus_coordinate_error_read,
    actual_native_plus_coordinate_error_read,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [scale x j]
    ring
  · apply Finset.sum_congr rfl
    intro j _
    have U := map_smul aL b (R j)
    change readSpinRealSlot (b • R j) a=b*readSpinRealSlot (R j) a at U
    rw [U]
    ring

#print axioms actual_native_real_spin_slot_commutes_with_same_axis_derivative
#print axioms actual_native_same_recentered_normalized_spinor_cube_system
end
end EMClassification.Tod3.SpinClifford
