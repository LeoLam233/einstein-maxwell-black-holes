import C30RTod5TheTrueWrittenAffineClockMeasuresItsExactInverseTimeEntryAndEveryActualComparisonMargin
import C30RTod5TheActualExtremeFixedAlphaMetricAndItsFixedLocalClockPayOneFullUniformAmbientAngleReserveWithoutSmoothnessAtTheZeroScaleR2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel

/-- The actual affine temporal coframe retains a uniform positive
dual square after a small fixed spatial wall is added. Only the true
inverse component bounds of this very metric enter the aperture. -/
theorem c30rTod5_one_true_inverse_square_margin_and_inverse_matrix_price_supply_a_uniform_small_spatial_wall_aperture
    (b m:ℝ)(b0:0≤b)(mp:0<m):
    ∃η>0,∀(G:Cov2)(φ:E→ℝ)(z:E),graphMatrixPrice (G z)⁻¹ b →
      m≤graphActualClockSquare G (axisRead 0) z →
      (∀i:Ix4,|graphActualClockCovector φ z i-
        graphActualClockCovector (axisRead 0) z i|≤η) →
      m/2≤graphActualClockSquare G φ z:=by
  let η:=min 1 (m/(96*(b+1)))
  have bp:0<b+1:=by linarith only [b0]
  have pos:0<96*(b+1):=mul_pos (by norm_num) bp
  have ηp:0<η:=lt_min one_pos (div_pos mp pos)
  have η1:η≤1:=min_le_left _ _
  have mη:η*(96*(b+1))≤m:=(le_div_iff₀ pos).mp (min_le_right _ _)
  refine ⟨η,ηp,?_⟩
  intro G φ z mat clock near
  let u:=graphActualClockCovector (axisRead 0) z
  let v:=graphActualClockCovector φ z
  let A:Matrix Ix4 Ix4 ℝ:=(G z)⁻¹
  have u1(i:Ix4):|u i|≤1:=by
    change |graphActualClockCovector (axisRead 0) z i|≤1
    unfold graphActualClockCovector chartPartial
    rw [(axisRead 0).fderiv]
    fin_cases i <;> norm_num [axisRead,eAxis]
  have v2(i:Ix4):|v i|≤2:=by
    have h:|v i-u i|≤η:=near i
    calc
      _=|(v i-u i)+u i|:=by rw [sub_add_cancel]
      _≤|v i-u i|+|u i|:=abs_add_le _ _
      _≤2:=by linarith only [h,u1 i,η1]
  have terms(i j:Ix4):|u i*(A i j*u j)-v i*(A i j*v j)|≤3*b*η:=by
    have e:u i*(A i j*u j)-v i*(A i j*v j)=
      A i j*((u i-v i)*v j+u i*(u j-v j)):=by ring
    have h₁:|u i-v i|≤η:=by rw [abs_sub_comm];exact near i
    have h₂:|u j-v j|≤η:=by rw [abs_sub_comm];exact near j
    have one:|(u i-v i)*v j|≤η*2:=by
      rw [abs_mul]
      exact mul_le_mul h₁ (v2 j) (abs_nonneg _) ηp.le
    have two:|u i*(u j-v j)|≤1*η:=by
      rw [abs_mul]
      exact mul_le_mul (u1 i) h₂ (abs_nonneg _) zero_le_one
    rw [e,abs_mul]
    calc
      _≤b*(|(u i-v i)*v j|+|u i*(u j-v j)|):=
        mul_le_mul (mat i j) (abs_add_le _ _) (abs_nonneg _) b0
      _≤b*(η*2+1*η):=mul_le_mul_of_nonneg_left (add_le_add one two) b0
      _=3*b*η:=by ring
  have q(ψ:E→ℝ):
      graphActualClockSquare G ψ z=
        -∑i:Ix4,∑j:Ix4,graphActualClockCovector ψ z i*
          (A i j*graphActualClockCovector ψ z j):=by
    simp [graphActualClockSquare,graphActualClockGradient,A,Matrix.mulVec,dotProduct,Finset.mul_sum]
  have d:|graphActualClockSquare G φ z-graphActualClockSquare G (axisRead 0) z|≤48*b*η:=by
    rw [q,q]
    change |-(∑i:Ix4,∑j:Ix4,v i*(A i j*v j)) - -(∑i:Ix4,∑j:Ix4,u i*(A i j*u j))|≤_
    rw [neg_sub_neg,←Finset.sum_sub_distrib]
    simp only [←Finset.sum_sub_distrib]
    calc
      _≤∑i:Ix4,|∑j:Ix4,(u i*(A i j*u j)-v i*(A i j*v j))| := Finset.abs_sum_le_sum_abs _ _
      _≤∑i:Ix4,∑j:Ix4,3*b*η:=Finset.sum_le_sum (fun i _=>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _=>terms i j)))
      _=48*b*η:=by
        norm_num [Ix4,Finset.sum_const,nsmul_eq_mul] <;> ring
  have vol:48*b*η≤m/2:=by nlinarith only [mη,ηp]
  have sum:=((abs_le.mp d).1)
  linarith only [vol,sum,clock]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_true_inverse_square_margin_and_inverse_matrix_price_supply_a_uniform_small_spatial_wall_aperture
