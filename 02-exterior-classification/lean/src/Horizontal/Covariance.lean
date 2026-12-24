import C30RSeatHorizontalGauge

/-! Naturality of the exact stationary rank map under a coordinate
change preserving the original generator. Complex two-forms retain
both real and imaginary parts at their actual point. -/
namespace EMClassification.Tod3.ChartCovariance
open StationaryRicci StationaryTransform Tod4
open scoped BigOperators Matrix
noncomputable section

theorem c30rRankChartChange (J : R4) (T w v : V4) (D : ℝ)
    (t : J *ᵥ T=T) (cov : ∀ j,w j=∑ a,J a j*v a) :
    J*actualRankA T w D=actualRankA T v D*J := by
  simp only [actualRankA,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul]
  congr 1
  ext i j
  simp only [Matrix.mul_apply,rankTerm_slot]
  have ti : (∑ k,J i k*T k)=T i := congrFun t i
  calc
    _ = (∑ k,J i k*T k)*(w j/D) := by simp only [Finset.sum_mul]; exact Finset.sum_congr rfl (fun k _=>by ring)
    _ = T i*((∑ k,J k j*v k)/D) := by rw [ti,cov]
    _ = _ := by
      simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _=>by ring)

theorem c30rRankMetricChartChange (J : R4) (T w v : V4) (D : ℝ) (g : R4)
    (t : J *ᵥ T=T) (cov : ∀ j,w j=∑ a,J a j*v a) :
    actualRankMetric (J.transpose*g*J) T w D=J.transpose*actualRankMetric g T v D*J := by
  let L := actualRankA T w D
  let R := actualRankA T v D
  have comp : J*L=R*J := c30rRankChartChange J T w v D t cov
  have ct : L.transpose*J.transpose=J.transpose*R.transpose := by
    simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose comp
  unfold actualRankMetric
  change D • (L.transpose*(J.transpose*g*J)*L)=J.transpose*(D • (R.transpose*g*R))*J
  rw [Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  calc
    _ = (L.transpose*J.transpose)*g*(J*L) := by noncomm_ring
    _ = (J.transpose*R.transpose)*g*(R*J) := by rw [ct,comp]
    _ = _ := by noncomm_ring

def c30rPull (J : R4) (Z : Two) := pullActualTwo (fun a i=>(J a i:ℂ)) Z

theorem c30rComplexRankChartChange (J : R4) (T w v : V4) (D : ℝ) (k : ℂ) (Z : Two)
    (t : J *ᵥ T=T) (cov : ∀ j,w j=∑ a,J a j*v a) :
    scaleForm k (c30rPull (actualRankA T w D) (c30rPull J Z))=
      c30rPull J (scaleForm k (c30rPull (actualRankA T v D) Z)) := by
  unfold c30rPull
  rw [←c30rTwoPull_product,c30rRankChartChange J T w v D t cov,c30rTwoPull_product,actual_pullConstant_scale]

theorem c30rPencilChartChange (J : R4) (a b : ℂ) (P Q : Two) :
    c30rPull J (fun i j=>a*P i j+b*Q i j)=
      (fun i j=>a*c30rPull J P i j+b*c30rPull J Q i j) := by
  funext i j
  unfold c30rPull pullActualTwo
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  ring

theorem c30rOriginalComplexOperandsChartChange (J : R4) (U Φ : ℂ) (F H : Two) (t : ℝ) :
    writtenAngleZFirst U Φ (c30rPull J F) (c30rPull J H) t=
      c30rPull J (writtenAngleZFirst U Φ F H t) ∧
    writtenAngleZSecond U (c30rPull J H) t=c30rPull J (writtenAngleZSecond U H t) := by
  let c : ℂ := (cosAngle t-1)/(2*denominator U (cosAngle t))
  let l : ℂ := -sinAngle t/2+sinAngle t*(1-U)*c
  have e₁ (P Q : Two) : writtenAngleZFirst U Φ P Q t=(fun i j=>(1:ℂ)*P i j+(-Φ*c)*Q i j) := by
    funext i j
    unfold writtenAngleZFirst gAngle rotatedG c
    ring
  have e₂ (P Q : Two) : writtenAngleZSecond U Q t=(fun i j=>(0:ℂ)*P i j+l*Q i j) := by
    funext i j
    unfold writtenAngleZSecond secondZ rotatedG l c
    ring
  exact ⟨(e₁ _ _).trans ((c30rPencilChartChange J 1 _ _ _).symm.trans (congrArg (c30rPull J) (e₁ F H).symm)),
    (e₂ (c30rPull J F) _).trans ((c30rPencilChartChange J 0 _ _ _).symm.trans (congrArg (c30rPull J) (e₂ F H).symm))⟩

/-- The differential of the actual gauge change carries every horizontal
lift for the new primitive to the lift for the old primitive. The
prescribed spatial covector is arbitrary; in §6 it is the same
-λ L ξ on the original section. No closedness of it is asserted. -/
theorem c30rActualGaugeCarriesLifts (ζ : SpaceTimeModel→ℝ) (x S : SpaceTimeModel)
    (w v : V4) (sp : ℝ) (der : HasFDerivAt ζ (c30rGaugeOne (v-w)) x) (clock : w 0=v 0) :
    let L := fun b : V4=>S+(sp-c30rGaugeOne b S) • eAxis 0
    fderiv ℝ (c30rTimeShift ζ) x (L v)=L w := by
  intro L
  let A := (c30rGaugeOne (v-w)).smulRight (eAxis 0)
  have J : HasFDerivAt (c30rTimeShift ζ) (ContinuousLinearMap.id ℝ SpaceTimeModel+A) x :=
    (hasFDerivAt_id x).add (der.smul_const (eAxis 0))
  have ec : c30rGaugeOne (v-w) (eAxis 0)=0 := (c30rGaugeOne_axis _ 0).trans (sub_eq_zero.mpr clock.symm)
  have ei : c30rGaugeOne (v-w) S=c30rGaugeOne v S-c30rGaugeOne w S := by
    unfold c30rGaugeOne
    simp only [sum_apply,smul_apply,smul_eq_mul,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [J.fderiv]
  change (S+(sp-c30rGaugeOne v S) • eAxis 0)+
    c30rGaugeOne (v-w) (S+(sp-c30rGaugeOne v S) • eAxis 0) • eAxis 0=
    S+(sp-c30rGaugeOne w S) • eAxis 0
  rw [map_add,map_smul,ec,smul_zero,add_zero,ei,add_assoc,←add_smul]
  ring_nf

#print axioms c30rRankMetricChartChange
#print axioms c30rComplexRankChartChange
#print axioms c30rOriginalComplexOperandsChartChange
#print axioms c30rActualGaugeCarriesLifts
end
end EMClassification.Tod3.ChartCovariance
