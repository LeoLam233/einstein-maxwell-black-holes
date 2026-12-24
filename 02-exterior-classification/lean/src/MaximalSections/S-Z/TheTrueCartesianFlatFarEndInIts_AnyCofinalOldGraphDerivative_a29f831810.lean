import C30RTod5TheActualIndependentRindlerWallsHaveTheirLiteralPhysicalComparisonClockCovectorsOnTheWholeGenuineOpenPositiveRatioRoom
import C30RTod5TheActualNonstationaryRindlerRectanglePaysTheSameOldGraphItsOriginalCentralTimeAngleWithoutAnyBoundarySlopeR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ

def c30rTod5FlatHarmonicLogRatioMetric (z:E):Mat :=
  Matrix.diagonal ![-1,(axisRead 1 z)⁻¹^2,1,1]

/-- The logarithm is a chart change in one actual Cartesian spatial
leg, not a replacement exterior geometry. Its inverse coefficient
r² compensates the r⁻¹ in the comparison covector, so all three
wall widths may be fixed before the original exterior rescaling. -/
theorem c30rTod5_the_flat_harmonic_reference_in_its_log_ratio_coordinates_pays_the_actual_three_wall_clock_without_a_width_cycle
    (B:ℝ)(Bp:0≤B)(z:E)(zp:0<axisRead 1 z):
    let G:=c30rTod5FlatHarmonicLogRatioMetric
    let cr:ℝ:=1/4
    let ca:ℝ:=1/4
    let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
    (G z).det<0 ∧ (G z)⁻¹=Matrix.diagonal ![-1,(axisRead 1 z)^2,1,1] ∧
      (13/16:ℝ)≤graphActualClockSquare G φ z :=by
  intro G cr ca φ
  let r:=axisRead 1 z
  let I:Mat:=Matrix.diagonal ![-1,r^2,1,1]
  have rp:0<r:=zp
  have det:(G z).det= -(r⁻¹^2):=by
    simp [G,c30rTod5FlatHarmonicLogRatioMetric,r,Matrix.det_diagonal,Fin.prod_univ_four]
  have nd:(G z).det<0:=det.symm ▸ neg_lt_zero.mpr (sq_pos_of_pos (inv_pos.mpr rp))
  have unit:IsUnit (G z).det:=isUnit_iff_ne_zero.mpr nd.ne
  have prod:I*G z=1:=by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [I,G,c30rTod5FlatHarmonicLogRatioMetric,r,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;>
      field_simp [rp.ne']
  have inv:(G z)⁻¹=I:=by
    calc
      _=1*(G z)⁻¹:=(Matrix.one_mul _).symm
      _=(I*G z)*(G z)⁻¹:=by rw [prod]
      _=I:=by rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ unit,Matrix.mul_one]
  have wall:=c30rTod5_the_true_physical_rectangular_wall_has_its_exact_log_radial_and_two_angular_covector_components
    B cr ca Bp (by norm_num [cr]) (by norm_num [ca]) z zp
  let a:= -deriv (c30rTod5CenteredRealFixedLogOrAngleWall cr) (Real.log r)
  let b:= -deriv (c30rTod5CenteredRealFixedLogOrAngleWall ca) (axisRead 2 z)
  let c:= -deriv (c30rTod5CenteredRealFixedLogOrAngleWall ca) (axisRead 3 z)
  have ca₁:|a|≤(1/4:ℝ):=wall.2.1
  have ca₂:|b|≤(1/4:ℝ):=wall.2.2.1
  have ca₃:|c|≤(1/4:ℝ):=wall.2.2.2.1
  have read:graphActualClockCovector φ z= ![1,a/r,b,c]:=wall.2.2.2.2.1
  have exactQ: graphActualClockSquare G φ z=1-a^2-b^2-c^2:=by
    unfold graphActualClockSquare graphActualClockGradient
    rw [read,inv]
    simp [I,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Matrix.diagonal_apply]
    field_simp [rp.ne'] <;> ring
  refine ⟨nd,inv,?_⟩
  rw [exactQ]
  have sq₁:a^2≤(1/4:ℝ)^2:=sq_le_sq.mpr (by simpa using ca₁)
  have sq₂:b^2≤(1/4:ℝ)^2:=sq_le_sq.mpr (by simpa using ca₂)
  have sq₃:c^2≤(1/4:ℝ)^2:=sq_le_sq.mpr (by simpa using ca₃)
  linarith only [sq₁,sq₂,sq₃]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_flat_harmonic_reference_in_its_log_ratio_coordinates_pays_the_actual_three_wall_clock_without_a_width_cycle
