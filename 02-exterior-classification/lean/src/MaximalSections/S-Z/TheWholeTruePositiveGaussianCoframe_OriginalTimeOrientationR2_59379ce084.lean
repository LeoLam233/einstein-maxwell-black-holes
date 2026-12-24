import C30RTod5TheSamePositiveGaussianMaterialWriterTransfersItsActualMetricIntoTheInstalledTravelFrameOnEitherSignedCopyR3
import C30RSeatEndsTheOneActualPositiveGravityMaterialArmHasTheSharpNormalMixedAndScreenCoframeOrdersForEveryActualLogRadialTimeAndAngularWordAtAllRealTimesR4

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap Metric C30RSeatEnds ClassificationInput WedgeEdge
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- Changing from the signed real Gaussian time to the actual
stationary time flips just the corresponding row and column of
the normalized Gram, with the same underlying physical tensor. -/
def c30rTod5SignedNativeGaussianGram (σ:ℝ)(G:C30RTod5AnnulusTensor):C30RTod5AnnulusTensor:=
  fun i j=>(if i=0 then σ else 1)*(if j=0 then σ else 1)*G i j

private theorem ordinary_foot_sign_same (κ σ a b c:ℝ)(sg:σ^2=1):
    c30rTod5SignedNativeGaussianGram σ (positiveGaussianCoframeFoot κ a b c)=
      positiveGaussianCoframeFoot κ a b c:=by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [c30rTod5SignedNativeGaussianGram,positiveGaussianCoframeFoot] <;>
    rw [←pow_two,sg,one_mul]

private theorem ordinary_gram_error_sign_same (σ:ℝ)(sg:σ^2=1)
    (G H:C30RTod5AnnulusTensor)(Hs:c30rTod5SignedNativeGaussianGram σ H=H)
    (i j:Ix4):
    |c30rTod5SignedNativeGaussianGram σ G i j-H i j|=|G i j-H i j|:=by
  have σ₁:|σ|=1:=by
    have ee:|σ|^2=1:=(sq_abs σ).trans sg
    have h:(|σ|-1)*(|σ|+1)=0:=by nlinarith only [ee]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))
  have hj: H i j=c30rTod5SignedNativeGaussianGram σ H i j:=
    (congrArg (fun A:C30RTod5AnnulusTensor=>A i j) Hs).symm
  let a:ℝ:=if i=0 then σ else 1
  let b:ℝ:=if j=0 then σ else 1
  have ap:|a|=1:=by unfold a;split <;> simp [σ₁]
  have bp:|b|=1:=by unfold b;split <;> simp [σ₁]
  calc
    |c30rTod5SignedNativeGaussianGram σ G i j-H i j|=
        |a*b*(G i j-H i j)|:=by
      congr 1
      change a*b*G i j-H i j=_
      conv_lhs => rw [hj]
      change a*b*G i j-a*b*H i j=_
      ring
    _=_:=by rw [abs_mul,abs_mul,ap,bp,one_mul,one_mul]

/-- The true ordinary positive end has one common radius bound,
before choosing any stationary translation or either signed page.
Every component of the normal, mixed, and angular error is included
in the native Gram norm. -/
theorem c30rTod5_each_true_positive_gaussian_angular_room_pays_its_uniform_normalized_gram_tolerance_at_all_original_times_and_either_time_hand
    (H:ClassificationInput (M:=M) (S:=S))(X:ℝ×(ℝ×Ω)→M)(κ T σ δ:ℝ)
    (kp:0<κ)(tp:0<T)(dp:0<δ)(sg:σ^2=1)(O:Set Ω)(Oo:IsOpen O)(y:Ω)(ys:y∈O)
    (field:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X κ T σ δ O):
    let K:=actualSingleNullCollarRead
    let g:=restMassActualNativeSpacetimeTensorPull (X∘K) H.g
    ∃d>0,Metric.closedBall y d⊆O ∧ ∀a>0,∃η>0,
      ∀z:E,∀ρ∈Ioo (0:ℝ) η,axisRead 1 z=κ*ρ^2/2 → (K z).2.2∈Metric.ball y d →
      let C:=positiveGaussianCoframeWriters κ ρ
      let f:=g (gncActualRadialFoot z)
      dist (c30rTod5SignedNativeGaussianGram σ (C.transpose*g z*C))
        (positiveGaussianCoframeFoot κ (f 2 2) (f 2 3) (f 3 3))<a:=by
  classical
  intro K g
  obtain ⟨w,wp,d,dp',closed,jet⟩:=
    the_true_physical_nondegenerate_normal_mixed_and_angular_metric_errors_on_the_original_material_chart_have_their_sharp_orders_under_all_fixed_scaled_words_at_all_real_times
      H X κ T σ δ kp tp dp O Oo y ys field
  choose B bp read using fun i j:Ix4=>jet i j []
  let A:ℝ:=∑ i:Ix4,∑ j:Ix4,B i j
  have Ap:0≤A:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>bp i j))
  have AB(i j:Ix4):B i j≤A:=
    (Finset.single_le_sum (fun j _=>bp i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _=>Finset.sum_nonneg (fun j _=>bp i j)) (Finset.mem_univ i))
  refine ⟨d,dp',closed,?_⟩
  intro a ap
  let η:=min 1 (min (w/(κ+1)) (a/(A+1)))
  have qκ:0<κ+1:=by positivity
  have qA:0<A+1:=by linarith only [Ap]
  refine ⟨η,lt_min zero_lt_one (lt_min (div_pos wp qκ) (div_pos ap qA)),?_⟩
  intro z ρ rp r θ C f
  have o:ρ≤1:=rp.2.le.trans (min_le_left _ _)
  have oo:ρ^2≤ρ:=by nlinarith only [mul_nonneg rp.1.le (sub_nonneg.mpr o)]
  have ww:ρ*(κ+1)<w:=(lt_div_iff₀ qκ).mp (rp.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have an:ρ*(A+1)<a:=(lt_div_iff₀ qA).mp (rp.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have rz:axisRead 1 z∈Ioo (0:ℝ) w:=by
    rw [r]
    refine ⟨div_pos (mul_pos kp (sq_pos_of_pos rp.1)) (by norm_num),?_⟩
    calc
      κ*ρ^2/2 ≤ κ*ρ/2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left oo kp.le) (by norm_num)
      _ ≤ ρ*(κ+1) := by nlinarith only [rp.1,mul_nonneg kp.le rp.1.le]
      _ < w := ww
  have R:positiveMaterialRadius κ z=ρ:=by
    unfold positiveMaterialRadius
    rw [r,show 2*(κ*ρ^2/2)/κ=ρ^2 by field_simp [kp.ne'] <;> ring,Real.sqrt_sq rp.1.le]
  have er(i j:Ix4):|(C.transpose*g z*C) i j-positiveGaussianCoframeFoot κ (f 2 2) (f 2 3) (f 3 3) i j|≤A*ρ:=by
    have H:=read i j z rz θ
    simp only [positiveMaterialWord] at H
    change |((positiveGaussianCoframeWriters κ (positiveMaterialRadius κ z)).transpose *
      g z * (positiveGaussianCoframeWriters κ (positiveMaterialRadius κ z))) i j -
      positiveGaussianCoframeFoot κ (f 2 2) (f 2 3) (f 3 3) i j|≤_ at H
    rw [R] at H
    have e:ρ^(positiveGaussianCoframeOrder i j)≤ρ:=by
      unfold positiveGaussianCoframeOrder
      split
      · rw [pow_one]
      · exact oo
    exact H.trans ((mul_le_mul_of_nonneg_left e (bp i j)).trans (mul_le_mul_of_nonneg_right (AB i j) rp.1.le))
  have error:dist (c30rTod5SignedNativeGaussianGram σ (C.transpose*g z*C))
      (positiveGaussianCoframeFoot κ (f 2 2) (f 2 3) (f 3 3))≤A*ρ:=by
    rw [dist_eq_norm]
    apply (Matrix.norm_le_iff _).mpr
    intro i j
    rw [Real.norm_eq_abs]
    change |c30rTod5SignedNativeGaussianGram σ (C.transpose*g z*C) i j -
      positiveGaussianCoframeFoot κ (f 2 2) (f 2 3) (f 3 3) i j|≤_
    rw [ordinary_gram_error_sign_same σ sg _ _ (ordinary_foot_sign_same κ σ _ _ _ sg)]
    exact er i j
    all_goals exact mul_nonneg Ap rp.1.le
  exact error.trans_lt (by nlinarith only [an,rp.1])
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_true_positive_gaussian_angular_room_pays_its_uniform_normalized_gram_tolerance_at_all_original_times_and_either_time_hand
