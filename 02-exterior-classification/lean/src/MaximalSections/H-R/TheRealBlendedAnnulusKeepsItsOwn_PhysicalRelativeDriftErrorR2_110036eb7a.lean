import C30RTod5ActualAnnularSwitchKeepsTheTrueModelTravelDirectionR2
import C30RTod5TheGenuineSignedTerminalChangeCarriesItsOwnPhysicalCappedTubeR2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_actual_shear_reads_same_clock_and_spatial_drift
    (Z V : Ix3→ℝ) :
    let u : SpaceTimeModel := WithLp.toLp 2 (Fin.cases (1:ℝ) V)
    actualFillingHeightMatrixApply (actualFillingADMShear Z 1) u =
      WithLp.toLp 2 (Fin.cases (1:ℝ) (V+Z)) := by
  intro u
  apply PiLp.ext
  intro i
  let k := rankTerm (fun i=>actualFillingADMSpatialShift Z i) actualFillingADMTimeCovector
  have A : actualFillingADMShear Z 1=1+k := by
    simp [actualFillingADMShear,actualRankA,k]
  have B : k.mulVec (fun j=>u j) i=actualFillingADMSpatialShift Z i := by
    change (∑ j : Ix4,k i j*u j)=actualFillingADMSpatialShift Z i
    rw [Fin.sum_univ_succ]
    simp [k,rankTerm_slot,u,actualFillingADMTimeCovector]
  let W : Ix4→ℝ := Fin.cases 1 (V+Z)
  change (actualFillingADMShear Z 1).mulVec (fun j=>u j) i=W i
  rw [A,Matrix.add_mulVec,Matrix.one_mulVec,Pi.add_apply,B]
  cases i using Fin.cases <;> simp [u,W,actualFillingADMSpatialShift]

private theorem c30rTod5_the_actual_annular_split_tensor_keeps_its_exact_shifted_square
    (a : ℝ) (h : Matrix Ix3 Ix3 ℝ) (Z V : Ix3→ℝ) :
    let u : SpaceTimeModel := WithLp.toLp 2 (Fin.cases (1:ℝ) V)
    actualFillingPair4 (actualFillingADMShiftMatrix (c30rTod5ActualTimeSpatialBlock (-a) h) Z 1) u u=
      -a+spinPhysicalQuadratic h (V+Z) := by
  intro u
  let B := c30rTod5ActualTimeSpatialBlock (-a) h
  let A := actualFillingADMShear Z 1
  change actualFillingPair4 (1 • (A.transpose*B*A)) u u=_
  rw [one_smul,actualFilling_matrix_pair_same_congruence]
  change actualFillingPair4 B
    (actualFillingHeightMatrixApply (actualFillingADMShear Z 1) u)
    (actualFillingHeightMatrixApply (actualFillingADMShear Z 1) u)=_
  rw [c30rTod5_actual_shear_reads_same_clock_and_spatial_drift Z V]
  let W : Ix4→ℝ := Fin.cases 1 (V+Z)
  change (∑ i : Ix4,(∑ j : Ix4,B i j*W j)*W i)=-a+spinPhysicalQuadratic h (V+Z)
  have row₀ : (∑ j : Ix4,B 0 j*W j)= -a := by
    rw [Fin.sum_univ_succ]
    simp [B,W,c30rTod5ActualTimeSpatialBlock]
  have row (i : Ix3) : (∑ j : Ix4,B i.succ j*W j)=∑ j : Ix3,h i j*(V+Z) j := by
    rw [Fin.sum_univ_succ]
    simp [B,W,c30rTod5ActualTimeSpatialBlock]
  rw [Fin.sum_univ_succ,row₀]
  simp only [row,W,Fin.cases_zero,Fin.cases_succ,mul_one]
  unfold spinPhysicalQuadratic
  apply congrArg (fun x : ℝ=> -a+x)
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The actual switch between physical and model coefficients already
preserves the very model's angular travel direction if the old
relative change of shift is small in the two physical spatial Grams.
The bound is relative to the two genuine squared lapses, not a
coordinate-size estimate of the unscaled full matrices. It remains
useful as the raw inverse clock blows up at an inner end. No separate
timelikeness of the original Killing field is required. -/
theorem c30rTod5_the_same_filled_switch_pays_its_exact_corotating_tangent_from_the_actual_relative_drift_price
    (G M : Matrix Ix4 Ix4 ℝ) (χ ε : ℝ) (χI : χ∈Icc (0:ℝ) 1)
    (ε₀ : 0≤ε) (ε₁ : ε<1)
    (g₀ : 0<c30rTod5NativeTemporalEndSquaredLapse G)
    (m₀ : 0<c30rTod5NativeTemporalEndSquaredLapse M) :
    let g := actualFillingReadOriginalADMShift G
    let m := actualFillingReadOriginalADMShift M
    let a := c30rTod5NativeTemporalEndpointMixedSquaredLapse G M χ
    let D := g-m
    let u : SpaceTimeModel := WithLp.toLp 2 (Fin.cases (1:ℝ) (-m))
    spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric G) D ≤
          ε*c30rTod5NativeTemporalEndSquaredLapse G →
    spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric M) D ≤
          ε*c30rTod5NativeTemporalEndSquaredLapse M →
    actualFillingPair4 (c30rTod5GenuineNativeTemporalCutoff G M χ) u u≤ -(1-ε)*a ∧
      actualFillingPair4 (c30rTod5GenuineNativeTemporalCutoff G M χ) u u<0 := by
  intro g m a D u dG dM
  let H := c30rTod5NativeTemporalEndpointMixedGram G M χ
  let Z := c30rTod5NativeTemporalEndpointMixedShift G M χ
  have r : -m+Z=(1-χ) • D := by
    funext i
    change -m i+((1-χ)*g i+χ*m i)=(1-χ)*(g i-m i)
    ring
  have A : 0<a := by
    change 0<(1-χ)*c30rTod5NativeTemporalEndSquaredLapse G+χ*c30rTod5NativeTemporalEndSquaredLapse M
    rcases eq_or_lt_of_le χI.1 with e|p
    · rw [←e,sub_zero,one_mul,zero_mul,add_zero]
      exact g₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr χI.2) g₀.le) (mul_pos p m₀)
  have gram : spinPhysicalQuadratic H D =
      (1-χ)*spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric G) D+
        χ*spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric M) D := by
    simp only [H,c30rTod5NativeTemporalEndpointMixedGram,spinPhysicalQuadratic,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have q : spinPhysicalQuadratic H D≤ε*a := by
    rw [gram]
    calc
      _ ≤ (1-χ)*(ε*c30rTod5NativeTemporalEndSquaredLapse G)+
          χ*(ε*c30rTod5NativeTemporalEndSquaredLapse M) :=
        add_le_add (mul_le_mul_of_nonneg_left dG (sub_nonneg.mpr χI.2)) (mul_le_mul_of_nonneg_left dM χI.1)
      _ = _ := by unfold a c30rTod5NativeTemporalEndpointMixedSquaredLapse; ring
  have scaled : spinPhysicalQuadratic H ((1-χ) • D)=(1-χ)^2*spinPhysicalQuadratic H D := by
    unfold spinPhysicalQuadratic
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have val : actualFillingPair4 (c30rTod5GenuineNativeTemporalCutoff G M χ) u u=
      -a+(1-χ)^2*spinPhysicalQuadratic H D := by
    change actualFillingPair4 (actualFillingADMShiftMatrix (c30rTod5ActualTimeSpatialBlock (-a) H) Z 1) u u=_
    rw [c30rTod5_the_actual_annular_split_tensor_keeps_its_exact_shifted_square a H Z (-m),r,scaled]
  have C : (1-χ)^2≤1 := by
    nlinarith only [χI.1,χI.2,mul_nonneg χI.1 (sub_nonneg.mpr χI.2)]
  have B : (1-χ)^2*spinPhysicalQuadratic H D≤ε*a :=
    (mul_le_mul_of_nonneg_left q (sq_nonneg _)).trans (mul_le_of_le_one_left (mul_nonneg ε₀ A.le) C)
  have margin : actualFillingPair4 (c30rTod5GenuineNativeTemporalCutoff G M χ) u u≤ -(1-ε)*a := by
    rw [val]
    linarith only [B]
  exact ⟨margin,margin.trans_lt (mul_neg_of_neg_of_pos (by linarith only [ε₁]) A)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_filled_switch_pays_its_exact_corotating_tangent_from_the_actual_relative_drift_price
