import C30RTod5TheRealBlendedAnnulusKeepsItsOwnModelClockUsingOnlyThePhysicalRelativeDriftErrorR2
import C30RTod5TrueScaledAnnuliKeepTheirOwnTemporalClockAndNativeUnitsR3

namespace EMClassification.Tod4
open Set Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_scaledSpatialQuadratic_is_dotProduct
    (h : Matrix Ix3 Ix3 ℝ) (x : Ix3→ℝ) :
    spinPhysicalQuadratic h x=x ⬝ᵥ (h.mulVec x) := by
  unfold spinPhysicalQuadratic dotProduct Matrix.mulVec
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j : Ix3,h i j*x i*x j)=x i*(∑ j : Ix3,h i j*x j)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem c30rTod5_scaledSpatialQuadratic_congr
    (h B : Matrix Ix3 Ix3 ℝ) (x : Ix3→ℝ) :
    spinPhysicalQuadratic (B.transpose*h*B) x=spinPhysicalQuadratic h (B.mulVec x) := by
  rw [c30rTod5_scaledSpatialQuadratic_is_dotProduct,c30rTod5_scaledSpatialQuadratic_is_dotProduct,
    ←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,dotProduct_mulVec,Matrix.vecMul_transpose]

private theorem c30rTod5_scaledSpatialQuadratic_smul
    (h : Matrix Ix3 Ix3 ℝ) (c : ℝ) (x : Ix3→ℝ) :
    spinPhysicalQuadratic h (c • x)=c^2*spinPhysicalQuadratic h x := by
  simp only [spinPhysicalQuadratic,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- In the actual triangular end coframe the true time price gains c²,
the spatial Gram is the same pullback, and the physical shift gains the
spatial part of the new time column. In particular, the shear term does
not disappear from either individual shift. -/
theorem c30rTod5_the_genuine_triangular_end_frame_transports_its_three_actual_ADM_slots
    (G A J : C30RTod5AnnulusTensor) (c : ℝ) (c0 : c≠0)
    (Gu : IsUnit G.det) (Au : IsUnit A.det) (Ju : IsUnit J.det)
    (E : A=J.transpose*G*J) (t : J 0 0=c) (x : ∀ j : Ix3,J 0 j.succ=0)
    (Gt : (G⁻¹) 0 0<0) :
    let B : Matrix Ix3 Ix3 ℝ := fun i j=>J i.succ j.succ
    let w : Ix3→ℝ := fun i=>J i.succ 0
    c30rTod5NativeTemporalEndSquaredLapse A=c^2*c30rTod5NativeTemporalEndSquaredLapse G ∧
      actualFillingAdaptedSpatialMetric A=B.transpose*actualFillingAdaptedSpatialMetric G*B ∧
      B.mulVec (actualFillingReadOriginalADMShift A)=w+c • (actualFillingReadOriginalADMShift G) := by
  intro B w
  have C : J.transpose*G=A*J⁻¹ := by
    calc
      J.transpose*G = (J.transpose*G)*(1:C30RTod5AnnulusTensor) := by rw [Matrix.mul_one]
      _ = (J.transpose*G)*(J*J⁻¹) := by rw [Matrix.mul_nonsing_inv J Ju]
      _ = A*J⁻¹ := by rw [E]; simp only [Matrix.mul_assoc]
  let D := J*A⁻¹*J.transpose
  have L : D*G=1 := by
    change (J*A⁻¹*J.transpose)*G=1
    rw [Matrix.mul_assoc (J*A⁻¹),C,←Matrix.mul_assoc,Matrix.mul_assoc J,
      Matrix.nonsing_inv_mul A Au,Matrix.mul_one,Matrix.mul_nonsing_inv J Ju]
  have inv : G⁻¹=D := by
    calc
      G⁻¹=(1:C30RTod5AnnulusTensor)*G⁻¹ := by rw [Matrix.one_mul]
      _=(D*G)*G⁻¹ := by rw [L]
      _=D := by rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv G Gu,Matrix.mul_one]
  have b := c30rTod5_the_actual_radial_and_angular_scaled_chart_preserves_temporality_with_its_true_time_unit
    G A J c c0 Gu Au Ju E t x
  let h := (A⁻¹) 0 0
  have hN : h≠0 := ((b.2).mp Gt).ne
  have pG : (G⁻¹) 0 0=c^2*h := b.1
  have lapse : c30rTod5NativeTemporalEndSquaredLapse A=c^2*c30rTod5NativeTemporalEndSquaredLapse G := by
    unfold c30rTod5NativeTemporalEndSquaredLapse
    rw [pG]
    change -h⁻¹=c^2*(-(c^2*h)⁻¹)
    field_simp [c0,hN]
  have gr : actualFillingAdaptedSpatialMetric A=B.transpose*actualFillingAdaptedSpatialMetric G*B := by
    ext i j
    change A i.succ j.succ=(B.transpose*actualFillingAdaptedSpatialMetric G*B) i j
    rw [E,Matrix.mul_apply,Fin.sum_univ_succ,x j, mul_zero,zero_add,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    rw [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply,x i,zero_mul,zero_add]
    rfl
  have col (i : Ix3) : (G⁻¹) i.succ 0=
      c*(w i*h+∑ j : Ix3,B i j*(A⁻¹) j.succ 0) := by
    rw [inv]
    change ((J*A⁻¹)*J.transpose) i.succ 0=_
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    simp only [Matrix.transpose_apply,t,x,mul_zero,Finset.sum_const_zero,add_zero]
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    change (w i*h+∑ j : Ix3,B i j*(A⁻¹) j.succ 0)*c=_
    exact mul_comm _ _
  refine ⟨lapse,gr,?_⟩
  funext i
  let S := ∑ j : Ix3,B i j*(A⁻¹) j.succ 0
  have T : (B.mulVec (actualFillingReadOriginalADMShift A)) i= -S/h := by
    change (∑ j : Ix3,B i j*(-((A⁻¹) j.succ 0)/h))= -S/h
    calc
      _=∑ j : Ix3,-(B i j*(A⁻¹) j.succ 0)/h := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _=(∑ j : Ix3,-(B i j*(A⁻¹) j.succ 0))/h := by rw [Finset.sum_div]
      _= -S/h := by dsimp only [S]; rw [Finset.sum_neg_distrib]
  rw [T]
  change -S/h=w i+c*(-((G⁻¹) i.succ 0)/(G⁻¹) 0 0)
  rw [pG,col]
  change -S/h=w i+c*(-(c*(w i*h+S))/(c^2*h))
  field_simp [c0,hN]
  <;> ring

/-- The two relative drift prices can now be verified in the same
rescaled/corotating frame, even when the original lapse goes to zero.
Both scale by the same c² as their own genuine lapse. An arbitrary
radial-angular shear and the angular part of the time derivative are
allowed; the shear cancels only in the difference of the two shifts. -/
theorem c30rTod5_the_two_real_annular_drift_prices_have_no_extra_loss_in_the_actual_corotating_scaled_frame
    (G M A N J : C30RTod5AnnulusTensor) (c : ℝ) (c0 : c≠0)
    (Gu : IsUnit G.det) (Mu : IsUnit M.det) (Au : IsUnit A.det) (Nu : IsUnit N.det)
    (Ju : IsUnit J.det) (EG : A=J.transpose*G*J) (EM : N=J.transpose*M*J)
    (t : J 0 0=c) (x : ∀ j : Ix3,J 0 j.succ=0)
    (Gt : (G⁻¹) 0 0<0) (Mt : (M⁻¹) 0 0<0) (ε : ℝ) :
    let U := actualFillingReadOriginalADMShift G-actualFillingReadOriginalADMShift M
    let V := actualFillingReadOriginalADMShift A-actualFillingReadOriginalADMShift N
    (spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric A) V≤
      ε*c30rTod5NativeTemporalEndSquaredLapse A ↔
      spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric G) U≤
      ε*c30rTod5NativeTemporalEndSquaredLapse G) ∧
    (spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric N) V≤
      ε*c30rTod5NativeTemporalEndSquaredLapse N ↔
      spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric M) U≤
      ε*c30rTod5NativeTemporalEndSquaredLapse M) := by
  intro U V
  let B : Matrix Ix3 Ix3 ℝ := fun i j=>J i.succ j.succ
  let w : Ix3→ℝ := fun i=>J i.succ 0
  obtain ⟨gA,gH,gZ⟩ :=
    c30rTod5_the_genuine_triangular_end_frame_transports_its_three_actual_ADM_slots G A J c c0 Gu Au Ju EG t x Gt
  obtain ⟨mA,mH,mZ⟩ :=
    c30rTod5_the_genuine_triangular_end_frame_transports_its_three_actual_ADM_slots M N J c c0 Mu Nu Ju EM t x Mt
  have shift : B.mulVec V=c • U := by
    change B.mulVec (actualFillingReadOriginalADMShift A-actualFillingReadOriginalADMShift N)=c • U
    rw [Matrix.mulVec_sub]
    change B.mulVec (actualFillingReadOriginalADMShift A) = w+c • (actualFillingReadOriginalADMShift G) at gZ
    change B.mulVec (actualFillingReadOriginalADMShift N) = w+c • (actualFillingReadOriginalADMShift M) at mZ
    rw [gZ,mZ,add_sub_add_left_eq_sub,←smul_sub]
  have gQ : spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric A) V=
      c^2*spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric G) U := by
    change actualFillingAdaptedSpatialMetric A=B.transpose*actualFillingAdaptedSpatialMetric G*B at gH
    calc
      _=spinPhysicalQuadratic (B.transpose*actualFillingAdaptedSpatialMetric G*B) V := by rw [gH]
      _=spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric G) (B.mulVec V) :=
        c30rTod5_scaledSpatialQuadratic_congr (actualFillingAdaptedSpatialMetric G) B V
      _=_ := by rw [shift,c30rTod5_scaledSpatialQuadratic_smul]
  have mQ : spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric N) V=
      c^2*spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric M) U := by
    change actualFillingAdaptedSpatialMetric N=B.transpose*actualFillingAdaptedSpatialMetric M*B at mH
    calc
      _=spinPhysicalQuadratic (B.transpose*actualFillingAdaptedSpatialMetric M*B) V := by rw [mH]
      _=spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric M) (B.mulVec V) :=
        c30rTod5_scaledSpatialQuadratic_congr (actualFillingAdaptedSpatialMetric M) B V
      _=_ := by rw [shift,c30rTod5_scaledSpatialQuadratic_smul]
  constructor
  · rw [gQ,gA,mul_left_comm ε]
    constructor
    · intro hh
      by_contra! bad
      exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left bad (sq_pos_of_ne_zero c0))
    · intro hh
      exact mul_le_mul_of_nonneg_left hh (sq_nonneg c)
  · rw [mQ,mA,mul_left_comm ε]
    constructor
    · intro hh
      by_contra! bad
      exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left bad (sq_pos_of_ne_zero c0))
    · intro hh
      exact mul_le_mul_of_nonneg_left hh (sq_nonneg c)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_genuine_triangular_end_frame_transports_its_three_actual_ADM_slots
#print axioms EMClassification.Tod4.c30rTod5_the_two_real_annular_drift_prices_have_no_extra_loss_in_the_actual_corotating_scaled_frame
