import integration_tod3.SpinActualPlusCoordinateJet
import integration_tod3.PairedFluxFourBound

/-! True coordinate H¹ bounds for the same normalized spinor.
A fixed compact Cartesian cube controls the coefficients of the
one physical modified connection. Its vanishing residual and the
normalized L² mass pay every actual first derivative. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry SpinRegularization
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10600000

theorem actual_real_linear_row_squared_control
    {I : Type*} [Fintype I] (c u : I→ℝ) (K : ℝ) (K₀ : 0≤K)
    (bound : ∀ i,|c i|≤K) :
    (∑ i,c i*u i)^2≤((Fintype.card I:ℕ):ℝ)*K^2*(∑ i,(u i)^2) := by
  classical
  have S : (∑ i,(c i)^2)≤((Fintype.card I:ℕ):ℝ)*K^2 := by
    calc
      _≤∑ _ : I,K^2 := Finset.sum_le_sum (fun i _=>sq_le_sq.mpr (by
        rw [abs_of_nonneg K₀]
        exact bound i))
      _=_ := by simp
  exact (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) c u).trans
    (mul_le_mul_of_nonneg_right S (Finset.sum_nonneg fun _ _=>sq_nonneg _))

theorem actual_native_plus_coordinate_error_read (h : SpatialCov2) (x : SpaceModel)
    (R : Ix3→Spin) (i : Ix3) (a : SpinRealSlot) :
    readSpinRealSlot (actualNativePlusCoordinateError h x R i) a=
      ∑ k : Ix3,actualSpinCoframe (h x) k i*readSpinRealSlot (R k) a := by
  let F := actualReadSpinRealSlotLinear a
  change F (∑ k : Ix3,actualSpinCoframe (h x) k i • R k)=_
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

theorem actual_real_spin_component_square_le_norm (q : Spin) (a : SpinRealSlot) :
    (readSpinRealSlot q a)^2≤sqSpin q := by
  rw [←actual_spin_components_sum_squares q]
  exact Finset.single_le_sum (fun b _=>sq_nonneg (readSpinRealSlot q b)) (Finset.mem_univ a)

theorem actual_native_normalized_same_chart_H1_slot_bound
    (h : SpatialCov2) (z : SpaceModel→Spin) (τ : SpaceModel→ℝ)
    (x : SpaceModel) (E : Tangent) (i : Ix3) (a : SpinRealSlot) (K : ℝ) (K₀ : 0≤K)
    (sy : ∀ b c,h x b c=h x c b)
    (po : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (coframe : ∀ k,|actualSpinCoframe (h x) k i|≤K)
    (coeff : ∀ b,|readSpinRealSlot (actualNativePlusCoordinateLower h x E i (spinRealSlotTest b)) a|≤K) :
    let q := fun y=>normalizedSpin (actualNativeRegSpinF z τ y) (z y)
    let R := actualNativeNormalizedPlusJet h z τ x E
    (readSpinRealSlot (actualNativeSpinPartial i q x) a)^2≤
      8*K^2*sqSpin (q x)+6*K^2*(∑ k : Ix3,sqSpin (R k)) := by
  intro q R
  let U := actualNativePlusCoordinateLower h x E i
  let r := fun b : SpinRealSlot=>readSpinRealSlot (U (spinRealSlotTest b)) a
  let c := fun k : Ix3=>actualSpinCoframe (h x) k i
  have Q := actual_native_normalized_plus_reads_true_coordinate_Dq h z τ x E i sy po
  dsimp only at Q
  change actualNativeSpinPartial i q x=U (q x)+actualNativePlusCoordinateError h x R i at Q
  rw [Q]
  have a₀ : readSpinRealSlot (U (q x)+actualNativePlusCoordinateError h x R i) a=
      readSpinRealSlot (U (q x)) a+readSpinRealSlot (actualNativePlusCoordinateError h x R i) a :=
    map_add (actualReadSpinRealSlotLinear a) _ _
  rw [a₀,actual_native_real_spin_endomorphism_matrix,actual_native_plus_coordinate_error_read]
  change ((∑ b,r b*readSpinRealSlot (q x) b)+(∑ k,c k*readSpinRealSlot (R k) a))^2≤_
  have A := actual_real_linear_row_squared_control r (fun b=>readSpinRealSlot (q x) b) K K₀ coeff
  have B := actual_real_linear_row_squared_control c (fun k=>readSpinRealSlot (R k) a) K K₀ coframe
  rw [actual_spin_components_sum_squares (q x)] at A
  norm_num at A B
  have Cr : ∑ k : Ix3,(readSpinRealSlot (R k) a)^2≤∑ k : Ix3,sqSpin (R k) :=
    Finset.sum_le_sum (fun k _=>actual_real_spin_component_square_le_norm (R k) a)
  have B' := B.trans (mul_le_mul_of_nonneg_left Cr (by positivity : 0≤3*K^2))
  let a₁ := ∑ b,r b*readSpinRealSlot (q x) b
  let b₁ := ∑ k,c k*readSpinRealSlot (R k) a
  change (a₁+b₁)^2≤_
  change a₁^2≤4*K^2*sqSpin (q x) at A
  change b₁^2≤3*K^2*(∑ k : Ix3,sqSpin (R k)) at B'
  nlinarith only [A,B',sq_nonneg (a₁-b₁)]

#print axioms actual_native_plus_coordinate_error_read
#print axioms actual_native_normalized_same_chart_H1_slot_bound
end
end EMClassification.Tod3.SpinClifford
