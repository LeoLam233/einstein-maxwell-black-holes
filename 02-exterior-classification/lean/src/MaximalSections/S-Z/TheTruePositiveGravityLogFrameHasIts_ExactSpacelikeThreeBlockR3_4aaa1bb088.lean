import C30RTod5TheActualPositiveGravityLogAndDepthHaveTheirExactOriginalCommonCoframeDifferentialsR2
import C30RSeatEndsTheOneExactPositiveAngularCoframeUsesOnlyTheSixOriginalMaterialCoefficientsAndTheirCommonNativePriceR2
import C30RTod5TheActualFourNativeMetricRowsGiveTheirOwnUniformBilinearBoundWithoutChangingTheCoframe
import TOD2_FORWARD_KN_ACTUAL_A_GENUINE_NEGATIVE_INVERSE_NORM_OF_THE_FOUR_RADIAL_COVECTOR_ROWS_PRODUCES_THE_TRUE_TIMELIKE_DUAL_OF_THE_PHYSICAL_SCALAR_ITSELF_UNDER_A_REAL_CHART_M76

namespace EMClassification.Tod4
open Set Function Matrix C30RSeatEnds WedgeEdge
open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.Recovery Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "N" => C30RTod5GaussianChartModel
private def c30rTod5SignedPositiveWrite (σ:ℝ) (u:N) : Ix4→ℝ :=
  ![σ*u.1,u.2.1,u.2.2.1,u.2.2.2]

private theorem c30rTod5_individual_signed_positive_write_is_bounded_by_native_norm
    (σ:ℝ) (sg:σ^2=1) (u:N) (i:Ix4) : |c30rTod5SignedPositiveWrite σ u i|≤‖u‖ := by
  have S : |σ|=1 := by
    have e : |σ|^2=1 := (sq_abs σ).trans sg
    have h : (|σ|-1)*(|σ|+1)=0 := by nlinarith only [e]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))
  have rad : ‖u.2.1‖≤‖u.2‖ := le_max_left _ _
  have angle : ‖u.2.2‖≤‖u.2‖ := le_max_right _ _
  have whole : ‖u.2‖≤‖u‖ := le_max_right _ _
  fin_cases i
  · change |σ*u.1|≤‖u‖
    rw [abs_mul,S,one_mul,←Real.norm_eq_abs]
    exact le_max_left _ _
  · change |u.2.1|≤‖u‖
    rw [←Real.norm_eq_abs];exact rad.trans whole
  · change |u.2.2.1|≤‖u‖
    rw [←Real.norm_eq_abs];exact (le_max_left ‖u.2.2.1‖ ‖u.2.2.2‖).trans (angle.trans whole)
  · change |u.2.2.2|≤‖u‖
    rw [←Real.norm_eq_abs];exact (le_max_right ‖u.2.2.1‖ ‖u.2.2.2‖).trans (angle.trans whole)

/-- On the same actual positive-gravity chart, the angular screen is
read at the actual point, rather than using a separately supplied
limit. The public exact Rindler coframe identity then pays the full
operator bound and the spatial quadratic expression simultaneously. -/
theorem c30rTod5_the_actual_nondegenerate_gaussian_frame_has_its_literal_original_spatial_quadratic_and_uniform_full_norm
    {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    (g:MetricField M) (Y:SpaceTimeModel→M) (z:SpaceTimeModel)
    (κ σ ρ f h k p q s A:ℝ) (kp:0<κ) (rp:0<ρ) (small:ρ≤1) (sig:σ^2=1) (A₀:0≤A)
    (rad:axisRead 1 z=κ*ρ^2/2)
    (raw:restMassActualNativeSpacetimeTensorPull Y g z=
      gncMetricMat (axisRead 1 z*(-2*κ+axisRead 1 z*f)) (axisRead 1 z*h) (axisRead 1 z*k) p q s)
    (rows:∀ i j,|gncMetricMat f h k p q s i j|≤A) :
    let J : SpaceTimeModel→L[ℝ]SpaceTimeModel:=mfderiv STModel STModel Y z
    let L:=J.comp (c30rTod5PositiveGaussianRelativeFrame κ σ ρ)
    let B:N→L[ℝ]N→L[ℝ]ℝ:=(g (Y z)).bilinearComp L L
    let P:=κ^2+1+A+(1+|κ|)^2*A
    ‖B‖≤16*P ∧ ∀(b:ℝ)(y:ℝ×ℝ), B (0,(b,y)) (0,(b,y))=
      (1+ρ^2*f/4)*b^2+ρ*b*(h*y.1+k*y.2)+(p*y.1^2+2*q*y.1*y.2+s*y.2^2) := by
  intro J L B P
  let rawG:=restMassActualNativeSpacetimeTensorPull Y g
  let U:=positiveGaussianCoframeWriters κ ρ
  let G:=U.transpose*rawG z*U
  let F:=positiveGaussianCoframeFoot κ p q s
  let D:=originalPositiveGaussianSixCoefficientMatrix κ f h k 0 0 0
  let G₀:SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ:=(g (Y z)).bilinearComp J J
  have pull(a b:SpaceTimeModel) : g (Y z) (J a) (J b)=frameTwoEval (rawG z) a.ofLp b.ofLp :=
    (norm_chartB_eq_bilinear_from_same_axes rawG z a b G₀ (fun _ _=>rfl)).symm.trans
        (kn_actual_original_frame_matrix_on_real_coordinate_vectors_equals_the_continuous_tensor_on_the_same_vectors
          rawG z a.ofLp b.ofLp).symm
  have W (w:N) : (c30rTod5PositiveGaussianRelativeFrame κ σ ρ w).ofLp=
      U *ᵥ (c30rTod5SignedPositiveWrite σ w) := by
    rw [(c30rTod5_the_actual_positive_gravity_log_clock_and_original_log_depth_read_one_invertible_physical_frame
      κ σ ρ kp rp sig z rad).2.2.2.2.2.2 w]
    funext i
    fin_cases i <;> simp [U,positiveGaussianCoframeWriters,c30rTod5SignedPositiveWrite,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;> ring
  have R (u v:N) : B u v=frameTwoEval G (c30rTod5SignedPositiveWrite σ u) (c30rTod5SignedPositiveWrite σ v) := by
    unfold G
    rw [frameTwoEval_pull,←W u,←W v]
    exact pull _ _
  have co (i j:Ix4) : G i j-F i j=ρ^(positiveGaussianCoframeOrder i j)*D i j := by
    unfold G rawG F D
    rw [raw,rad]
    have h:=the_same_positive_gaussian_frame_pays_the_literal_native_six_coefficient_matrix
      κ ρ f h k p q s 0 0 0 kp.ne' rp.ne' i j
    simpa only [mul_zero,add_zero] using h
  have row (i j:Ix4) : |G i j|≤P := by
    have fB : |f|≤A := rows 0 0
    have hB : |h|≤A := rows 0 2
    have kB : |k|≤A := rows 0 3
    have aB : |p|≤A := rows 2 2
    have bB : |q|≤A := rows 2 3
    have cB : |s|≤A := rows 3 3
    have zero : |(0:ℝ)|≤A := by simpa using A₀
    have eD := the_original_six_uniformly_bounded_material_coefficients_bound_the_whole_genuine_normalized_coframe_factor
      κ f h k 0 0 0 A A₀ fB hB kB zero zero zero i j
    have F₀ : |F i j|≤κ^2+1+A := by
      fin_cases i <;> fin_cases j <;> simp [F,positiveGaussianCoframeFoot,abs_pow] <;>
        linarith only [A₀,sq_nonneg κ,aB,bB,cB,sq_abs κ]
    have ρP : |ρ^(positiveGaussianCoframeOrder i j)|≤1 := by
      rw [abs_of_nonneg (pow_nonneg rp.le _)]
      exact pow_le_one₀ rp.le small
    calc
      |G i j|=|(G i j-F i j)+F i j|:=by rw [sub_add_cancel]
      _≤|G i j-F i j|+|F i j|:=abs_add_le _ _
      _≤(1+|κ|)^2*A+(κ^2+1+A):=by
        apply add_le_add _ F₀
        rw [co,abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) ρP).trans eD
      _=P:=by dsimp [P];ring
  have bd := c30rTod5_the_actual_four_native_metric_slots_bound_the_operator_norm_in_the_same_physical_columns
    B G (c30rTod5SignedPositiveWrite σ) P 1 (by dsimp [P];positivity) zero_le_one R row
      (fun u i=>by simpa only [one_mul] using c30rTod5_individual_signed_positive_write_is_bounded_by_native_norm σ sig u i)
  refine ⟨by simpa only [one_pow,mul_one] using bd,?_⟩
  have exactG (i j : Ix4) : G i j=F i j+ρ^(positiveGaussianCoframeOrder i j)*D i j := by
    exact (sub_eq_iff_eq_add.mp (co i j)).trans (add_comm _ _)
  intro b y
  rw [R]
  simp only [frameTwoEval,Matrix.mulVec,dotProduct,Fin.sum_univ_four,exactG]
  simp [F,D,positiveGaussianCoframeFoot,originalPositiveGaussianSixCoefficientMatrix,positiveGaussianCoframeOrder,
    c30rTod5SignedPositiveWrite,frameTwoEval,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_nondegenerate_gaussian_frame_has_its_literal_original_spatial_quadratic_and_uniform_full_norm
