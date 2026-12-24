import integration_tod3.StationaryRankMetricInverse

/-! C30R L3046–3054. Actual post-transform Killing one-form in
the same chart, still valid where the original stationary vector
is null. The only nonzero requirement is D, not f. -/
namespace EMClassification.Tod3.StationaryTransform
open Matrix
open scoped BigOperators Matrix
noncomputable section

def stationaryFlat (g : R4) (T : V4) : V4 := T ᵥ* g
def stationaryNorm (g : R4) (T : V4) : ℝ := -(stationaryFlat g T ⬝ᵥ T)

theorem rankTerm_eq_vecMulVec (T w : V4) : rankTerm T w=Matrix.vecMulVec T w := by
  ext i j
  exact rankTerm_slot T w i j

theorem actual_rank_moves_same_Killing (T w : V4) (D : ℝ) (D0 : D≠0)
    (hw : (∑ i,T i*w i)=1-D) :
    actualRankA T w D *ᵥ T=D⁻¹ • T := by
  unfold actualRankA
  rw [Matrix.add_mulVec,Matrix.one_mulVec]
  ext i
  have h (i : Ix4) :
      (rankTerm T (fun j=>w j/D) *ᵥ T) i =
        T i*((∑ j,T j*w j)/D) := by
    simp only [Matrix.mulVec, dotProduct,rankTerm_slot,div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [Pi.add_apply,h,hw]
  change T i + T i*((1-D)/D)=D⁻¹*T i
  field_simp
  ring

theorem actual_rank_Killing_flat (g : R4) (T w : V4) (D : ℝ) (D0 : D≠0)
    (hw : (∑ i,T i*w i)=1-D) :
    stationaryFlat (actualRankMetric g T w D) T =
      fun i=>stationaryFlat g T i-stationaryNorm g T*w i/D := by
  let A := actualRankA T w D
  have hA : A *ᵥ T=D⁻¹ • T := actual_rank_moves_same_Killing T w D D0 hw
  unfold stationaryFlat stationaryNorm actualRankMetric
  change T ᵥ* (D • (A.transpose*g*A)) = _
  rw [Matrix.vecMul_smul,←Matrix.vecMul_vecMul,←Matrix.vecMul_vecMul,Matrix.vecMul_transpose,hA,
    Matrix.smul_vecMul,Matrix.smul_vecMul,smul_smul,mul_inv_cancel₀ D0,one_smul]
  unfold A actualRankA
  rw [Matrix.vecMul_add,Matrix.vecMul_one,rankTerm_eq_vecMulVec,Matrix.vecMul_vecMulVec]
  ext i
  change (T ᵥ* g) i + ((T ᵥ* g) ⬝ᵥ T)*(w i/D) =
    (T ᵥ* g) i-(-((T ᵥ* g) ⬝ᵥ T))*w i/D
  ring

#print axioms actual_rank_moves_same_Killing
#print axioms actual_rank_Killing_flat
end
end EMClassification.Tod3.StationaryTransform

