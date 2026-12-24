import C30RSeatEndsTheActualNondegenerateGaussianMetricInItsOwnScaledPhysicalTimeRadiusAndAngularCoframeFactorsEveryNormalAndAngularErrorAtExactlyItsNativeOrderR2
open Set Filter Function Topology
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3 ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge
open SpinClifford StationaryRicci ChartCovariance
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]



def originalPositiveGaussianSixCoefficientMatrix (κ l h k a b c:ℝ):Matrix Ix4 Ix4 ℝ:=
 !![κ^2/4*l,κ/4*l,κ/2*h,κ/2*k;κ/4*l,1/4*l,1/2*h,1/2*k;κ/2*h,1/2*h,κ/2*a,κ/2*b;κ/2*k,1/2*k,κ/2*b,κ/2*c]

theorem the_same_positive_gaussian_frame_pays_the_literal_native_six_coefficient_matrix (κ ρ l h k p q s a b c:ℝ)(kp:κ≠0)(rp:ρ≠0):
 let r:=κ*ρ^2/2
 let L:=positiveGaussianCoframeWriters κ ρ
 let g:=gncMetricMat (r*(-2*κ+r*l)) (r*h) (r*k) (p+r*a) (q+r*b) (s+r*c)
 ∀i j:Ix4,(L.transpose*g*L) i j-positiveGaussianCoframeFoot κ p q s i j=
 ρ^(positiveGaussianCoframeOrder i j)*originalPositiveGaussianSixCoefficientMatrix κ l h k a b c i j:=by
 intro r L g i j
 fin_cases i <;> fin_cases j <;> simp [r,L,g,positiveGaussianCoframeWriters,positiveGaussianCoframeOrder,positiveGaussianCoframeFoot,originalPositiveGaussianSixCoefficientMatrix,gncMetricMat,Matrix.mul_apply,Fin.sum_univ_four,Matrix.transpose_apply] <;> field_simp [kp,rp] <;> ring

/-- A single uniform estimate for the three normal data and the three angular
radial quotients bounds the coordinate factor in *the same* coframe.
No choice of a new factor supplied by an existential is needed. -/
theorem the_original_six_uniformly_bounded_material_coefficients_bound_the_whole_genuine_normalized_coframe_factor
 (κ l h k a b c K:ℝ)(hp:0≤K)
 (hl:|l|≤K)(hh:|h|≤K)(hk:|k|≤K)(ha:|a|≤K)(hb:|b|≤K)(hc:|c|≤K):
 ∀i j:Ix4,|originalPositiveGaussianSixCoefficientMatrix κ l h k a b c i j|≤
 (1+|κ|)^2*K:=by
 have ak:0≤|κ|:=abs_nonneg _
 have a1:(1:ℝ)/2≤(1+|κ|)^2:=by nlinarith [sq_nonneg |κ|]
 have a2:(1:ℝ)/4≤(1+|κ|)^2:=by linarith
 have b1:|κ|/2≤(1+|κ|)^2:=by nlinarith [sq_nonneg |κ|]
 have b2:|κ|/4≤(1+|κ|)^2:=by nlinarith [sq_nonneg |κ|]
 have ck:|κ|^2/4≤(1+|κ|)^2:=by nlinarith [sq_nonneg |κ|]
 have inv2:(2:ℝ)⁻¹≤(1+|κ|)^2:=by simpa only [one_div] using a1
 have inv4:(4:ℝ)⁻¹≤(1+|κ|)^2:=by simpa only [one_div] using a2
 have ksq:κ^2/4≤(1+|κ|)^2:=by simpa only [sq_abs] using ck
 intro i j
 fin_cases i <;> fin_cases j <;> simp [originalPositiveGaussianSixCoefficientMatrix,abs_mul,abs_div,abs_pow] <;>
   first | exact mul_le_mul ksq hl (abs_nonneg _) (sq_nonneg _)
         | exact mul_le_mul b2 hl (abs_nonneg _) (sq_nonneg _)
         | exact mul_le_mul b1 hh (abs_nonneg _) (sq_nonneg _)
         | exact mul_le_mul b1 hk (abs_nonneg _) (sq_nonneg _)
         | exact mul_le_mul b1 ha (abs_nonneg _) (sq_nonneg _)
         | exact mul_le_mul b1 hb (abs_nonneg _) (sq_nonneg _)
         | exact mul_le_mul b1 hc (abs_nonneg _) (sq_nonneg _)
         | exact mul_le_mul inv2 hh (abs_nonneg _) (sq_nonneg _)
         | exact mul_le_mul inv2 hk (abs_nonneg _) (sq_nonneg _)
         | exact mul_le_mul inv4 hl (abs_nonneg _) (sq_nonneg _)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_positive_gaussian_frame_pays_the_literal_native_six_coefficient_matrix
#print axioms EMClassification.C30RSeatEnds.the_original_six_uniformly_bounded_material_coefficients_bound_the_whole_genuine_normalized_coframe_factor
