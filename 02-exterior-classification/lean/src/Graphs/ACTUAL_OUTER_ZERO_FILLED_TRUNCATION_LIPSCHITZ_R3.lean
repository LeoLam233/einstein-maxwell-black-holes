import TOD4_GRAPH_ACTUAL_OUTER_ZERO_FILLED_TRUNCATION_CONTINUOUS_R2
import TOD4_GRAPH_ACTUAL_OUTER_BALL_RAY_FIRST_VARIATION_R6
import TOD4_S1_ACTUAL_WEAK_HEIGHT_CONTACT_LINE_LIPSCHITZ

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

theorem actualOuterHeight_same_filled_truncation_derivative_where_nonzero
    (B R₀ : ℝ) (B0 : 0<B) (u : SpaceModel→ℝ) (x : SpaceModel)
    (W : actualOuterHeightZeroFilled B R₀ u x≠0)
    (D : R₀<‖x‖→DifferentiableAt ℝ u x) :
    HasFDerivAt (actualOuterHeightZeroFilled B R₀ u) (fderiv ℝ u x) x := by
  have R : R₀<‖x‖ := lt_of_not_ge (fun H=>W (ite_eq_left H))
  have A : B < |u x| := lt_of_not_ge (fun H=>W
    ((ite_eq_right R.not_ge).trans (actualOuterHeight_same_truncation_vanishes_below_threshold B u x H)))
  have C := (D R).continuousAt
  by_cases P : B<u x
  · have E : actualOuterHeightZeroFilled B R₀ u =ᶠ[𝓝 x] fun y=>u y-B := by
      filter_upwards [continuous_norm.continuousAt.tendsto.eventually (Ioi_mem_nhds R),
        C.tendsto.eventually (Ioi_mem_nhds P)] with y Y Q
      have N : -u y-B≤0 := by linarith only [B0,Q]
      simp only [actualOuterHeightZeroFilled,ite_eq_right Y.not_ge,actualOuterSignedHeightTruncation,
        max_eq_right N,max_eq_left (sub_nonneg.mpr Q.le),sub_zero]
    exact ((D R).hasFDerivAt.sub_const B).congr_of_eventuallyEq E
  · have P' : u x< -B := by
      by_contra N
      exact A.not_ge (abs_le.mpr ⟨le_of_not_gt N,le_of_not_gt P⟩)
    have E : actualOuterHeightZeroFilled B R₀ u =ᶠ[𝓝 x] fun y=>u y+B := by
      filter_upwards [continuous_norm.continuousAt.tendsto.eventually (Ioi_mem_nhds R),
        C.tendsto.eventually (Iio_mem_nhds P')] with y Y Q
      have N : u y-B≤0 := by linarith only [B0,Q]
      have O : 0≤ -u y-B := by linarith only [Q]
      simp only [actualOuterHeightZeroFilled,ite_eq_right Y.not_ge,actualOuterSignedHeightTruncation,
        max_eq_right N,max_eq_left O]
      ring
    exact ((D R).hasFDerivAt.add_const B).congr_of_eventuallyEq E

/-- A chord through the zero-filled part does not pay any new slope;
the two nonzero end pieces are charged using the true original
gradient, without requiring the annulus to be convex. -/
theorem actualOuterHeight_same_filled_truncation_LipschitzOn_convex_ball
    (R₀ B : ℝ) (B0 : 0<B) (u : SpaceModel→ℝ)
    (U : Set SpaceModel) (Uc : Convex ℝ U) (L : NNReal)
    (C : ∀ x,R₀≤‖x‖→ContinuousAt u x) (S : ∀ x,‖x‖=R₀→|u x|≤B)
    (D : ∀ x∈U,R₀<‖x‖→DifferentiableAt ℝ u x ∧ ‖fderiv ℝ u x‖≤(L:ℝ)) :
    LipschitzOnWith L (actualOuterHeightZeroFilled B R₀ u) U := by
  let w := actualOuterHeightZeroFilled B R₀ u
  have wC : Continuous w := actualOuterHeight_same_zero_filled_truncation_continuous B R₀ u C S
  apply LipschitzOnWith.of_dist_le_mul
  intro x X y Y
  let r := fun t : ℝ=>actualOuterHeightRayMap y t x
  let f := fun t : ℝ=>w (r t)
  have rC : Continuous r := by
    unfold r actualOuterHeightRayMap
    exact continuous_const.add (continuous_id.smul continuous_const)
  have rU (t : ℝ) (T : t∈Ioo (0:ℝ) 1) : r t∈U := by
    change y+t • (x-y)∈U
    rw [show y+t • (x-y)=(1-t) • y+t • x by rw [smul_sub,sub_smul,one_smul]; abel]
    exact Uc Y X (sub_nonneg.mpr T.2.le) T.1.le (sub_add_cancel _ _)
  have read (t : ℝ) (T : t∈Ioo (0:ℝ) 1) (F : f t≠0) :
      DifferentiableAt ℝ f t ∧ |deriv f t|≤(L:ℝ)*‖x-y‖ := by
    have RR : R₀<‖r t‖ := lt_of_not_ge (fun N=>F (ite_eq_left N))
    have WW := actualOuterHeight_same_filled_truncation_derivative_where_nonzero
      B R₀ B0 u (r t) F (fun H=>(D _ (rU t T) H).1)
    have fl := actualOuterHeight_same_graph_segment_actual_derivative w y x t WW.differentiableAt
    have le := (fderiv ℝ u (r t)).le_opNorm (x-y)
    have h := mul_le_mul_of_nonneg_right (D _ (rU t T) RR).2 (norm_nonneg (x-y))
    refine ⟨fl.differentiableAt,?_⟩
    rw [show deriv f t=fderiv ℝ w (r t) (x-y) from fl.deriv,WW.fderiv,←Real.norm_eq_abs]
    exact le.trans h
  have price := actualS1_same_height_on_weak_contact_and_original_cut_line_is_Lipschitz
    f (fun _=>0) 0 1 ((L:ℝ)*‖x-y‖) zero_le_one (wC.comp rC) continuous_const read
    (fun a _ b _ H=>by simp only [sub_self,abs_zero]; exact mul_nonneg (by positivity) (sub_nonneg.mpr H))
  have lo : f 0=w y := by simp [f,r,actualOuterHeightRayMap]
  have hi : f 1=w x := by
    change w (y+(1:ℝ) • (x-y))=w x
    rw [one_smul,show y+(x-y)=x by abel]
  rw [lo,hi,sub_zero,mul_one] at price
  simpa only [Real.dist_eq,dist_eq_norm,Real.norm_eq_abs] using price

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuterHeight_same_filled_truncation_derivative_where_nonzero
#print axioms EMClassification.Tod4.actualOuterHeight_same_filled_truncation_LipschitzOn_convex_ball