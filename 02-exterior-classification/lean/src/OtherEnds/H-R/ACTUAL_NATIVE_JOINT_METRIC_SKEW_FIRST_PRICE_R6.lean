import TOD6_OTHER_END_ACTUAL_NATIVE_KID_SKEW_MATRIX_LIMIT_R2
import TOD6_OTHER_END_ACTUAL_NATIVE_METRIC_BLOCK_ORDINARY_FIRST_PRICE_R4
import TOD6_OTHER_END_ACTUAL_NATIVE_SKEW_UNIFORM_VALUES_AND_DERIVATIVE_R2
open Set Filter Function
open scoped Topology Manifold Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The two inputs of the original Hodge algebra are jointly
differentiable with the true first decay rate, in the very same end
coordinates. The metric and Killing field are not varied independently. -/
theorem OriginalKIDEndContext.other_end_actual_native_joint_metric_skew_first_price
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    let F := fun y => ((fun i j : Ix4 => Q.actualOtherEndNativeFrameMetric y i j),(fun i j : Ix4 => Q.actualOtherEndNativeKillingSkewMatrix y i j))
    ∃ R ≥ max Q.R 1, ∃ C > 0, ∀ x : SpaceModel, R < ‖x‖ →
      DifferentiableAt ℝ F x ∧ ‖fderiv ℝ F x‖ ≤ C*‖x‖^(-1-Q.selectedEnd.exponent) := by
  intro F
  obtain ⟨R,hR,C,hC,hG⟩ := Q.other_end_actual_native_metric_block_ordinary_first_price
  obtain ⟨r,hr,c,hc,A,hL⟩ := Q.other_end_actual_native_skew_uniform_values_and_derivative
  let B := max C c
  refine ⟨max R r,hR.trans (le_max_left _ _),B,hC.trans_le (le_max_left _ _),?_⟩
  intro x hx
  let w : ℝ := ‖x‖^(-1-Q.selectedEnd.exponent)
  have hw : 0 ≤ w := Real.rpow_nonneg (norm_nonneg _) _
  obtain ⟨hGD,hGB⟩ := hG x ((le_max_left R r).trans_lt hx)
  obtain ⟨hLD,_,_,hLB⟩ := hL x ((le_max_right R r).trans_lt hx)
  have dL := hLD.differentiableAt (by simp)
  have hSlot (i j : Ix4) :
      HasFDerivAt (fun y => Q.actualOtherEndNativeKillingSkewMatrix y i j)
        ((ContinuousLinearMap.proj (i,j)).comp (fderiv ℝ Q.normOriginalKIDSkewVec x)) x := by
    let J : ((Ix4 × Ix4) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (i,j)
    change HasFDerivAt (J ∘ Q.normOriginalKIDSkewVec) (J.comp (fderiv ℝ Q.normOriginalKIDSkewVec x)) x
    exact J.hasFDerivAt.comp x dL.hasFDerivAt
  have hPrice (i j : Ix4) : ‖fderiv ℝ (fun y => Q.actualOtherEndNativeKillingSkewMatrix y i j) x‖ ≤ c*w := by
    rw [(hSlot i j).fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc.le hw)
    intro u
    change ‖fderiv ℝ Q.normOriginalKIDSkewVec x u (i,j)‖ ≤ _
    exact (norm_le_pi_norm _ _).trans (((fderiv ℝ Q.normOriginalKIDSkewVec x).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hLB (norm_nonneg _)))
  obtain ⟨hFD,hFB⟩ := other_end_actual_matrix_derivative_bound_from_same_entries
    (fun y (i j : Ix4) => Q.actualOtherEndNativeKillingSkewMatrix y i j) x (c*w) (mul_nonneg hc.le hw)
    (fun i j => (hSlot i j).differentiableAt) hPrice
  have hJ := hGD.hasFDerivAt.prodMk hFD.hasFDerivAt
  refine ⟨hJ.differentiableAt,?_⟩
  rw [hJ.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (hC.trans_le (le_max_left _ _)).le hw)
  intro u
  change max ‖fderiv ℝ (fun y (i j : Ix4) => Q.actualOtherEndNativeFrameMetric y i j) x u‖
    ‖fderiv ℝ (fun y (i j : Ix4) => Q.actualOtherEndNativeKillingSkewMatrix y i j) x u‖ ≤ (B*w)*‖u‖
  exact max_le
    (((fderiv ℝ (fun y (i j : Ix4) => Q.actualOtherEndNativeFrameMetric y i j) x).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hGB.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)) (norm_nonneg _)))
    (((fderiv ℝ (fun y (i j : Ix4) => Q.actualOtherEndNativeKillingSkewMatrix y i j) x).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hFB.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw)) (norm_nonneg _)))

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_joint_metric_skew_first_price