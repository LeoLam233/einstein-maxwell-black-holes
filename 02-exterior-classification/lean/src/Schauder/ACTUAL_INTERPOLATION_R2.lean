import TOD4_GRAPH_APPENDIX_ACTUAL_HOLDER_HESSIAN_CLASSICAL_R2
import TOD4_SCHAUDER_ACTUAL_COMPACT_SMOOTH_HOLDER_R3
import TOD6_HORIZON_APPENDIX_ACTUAL_JET_CHORD
import Mathlib.Analysis.Calculus.MeanValue

/-! Sup-to-C^{1,α} interpolation at an interior buffer.
The original Hessian coefficient becomes small with t. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_classical_rows_on_convex_hessian_controls_slopes
    (U O : Set SpaceModel) (o : IsOpen O) (s : U⊆O) (cv : Convex ℝ U)
    (u : SpaceModel→ℝ) (uC : ContDiffOn ℝ 2 u O) (K : ℝ) (hK : 0≤K)
    (H : ∀ x∈U,∀ i j,|graphCoreHessian u x i j|≤K) (j : Ix3) :
    ∀ x∈U,∀ y∈U,|graphDir (endUnitAxis j) u x-graphDir (endUnitAxis j) u y|≤3*K*‖x-y‖ := by
  let f := graphDir (endUnitAxis j) u
  have fc : ContDiffOn ℝ 1 f O :=
    (uC.fderiv_of_isOpen o (m:=1) (by norm_num)).clm_apply contDiffOn_const
  have fd (x : SpaceModel) (hx : x∈U) : DifferentiableAt ℝ f x :=
    ((fc.contDiffAt (o.mem_nhds (s hx))).differentiableAt one_ne_zero)
  have D (x : SpaceModel) (hx : x∈U) : ‖fderiv ℝ f x‖≤3*K := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    conv_lhs => rw [←sum_smul_endUnitAxis v,map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      (∑ i : Ix3,‖(fderiv ℝ f x) (v i • endUnitAxis i)‖) ≤
          ∑ i : Ix3,‖v‖*K := by
        apply Finset.sum_le_sum
        intro i _
        rw [map_smul,norm_smul,Real.norm_eq_abs (v i),Real.norm_eq_abs ((fderiv ℝ f x) (endUnitAxis i))]
        exact mul_le_mul (by
          simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le v i)) (H x hx i j) (abs_nonneg _) (norm_nonneg _)
      _ = 3*K*‖v‖ := by simp; ring
  intro x hx y hy
  rw [←Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le fd D cv hy hx

theorem actualGraph_slope_increment_price_from_original_sup
    (z : SpaceModel) (r R t M K : ℝ) (t₀ : 0<t) (buf : r+t<R)
    (u : SpaceModel→ℝ) (uC : ContDiffOn ℝ 2 u (ball z R))
    (K₀ : 0≤K) (U : ∀ x∈ball z R,|u x|≤M)
    (H : ∀ x∈ball z R,∀ i j,|graphCoreHessian u x i j|≤K) :
    ∀ x∈closedBall z r,∀ j,|graphDir (endUnitAxis j) u x|≤2*M/t+3*K*t := by
  intro x hx j
  let Y := fun s : ℝ=>x+s • endUnitAxis j
  let f := u∘Y
  have ax : ‖endUnitAxis j‖=1 := horizon_appendix_endUnitAxis_norm j
  have W (s : ℝ) (hs : s∈Icc 0 t) : Y s∈ball z R := by
    rw [mem_ball,dist_eq_norm,show Y s-z=(x-z)+s • endUnitAxis j by unfold Y; abel]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,ax,mul_one]
    have a : ‖x-z‖≤r := by simpa only [mem_closedBall,dist_eq_norm] using hx
    linarith only [a,hs.2,buf]
  have yD (s : ℝ) : HasDerivAt Y (endUnitAxis j) s := by
    simpa only [Y,id_eq,one_smul] using
      (((hasDerivAt_id s).smul_const (endUnitAxis j)).const_add x)
  have F (s : ℝ) (hs : s∈Icc 0 t) :
      HasDerivAt f (graphDir (endUnitAxis j) u (Y s)) s :=
    (((uC.contDiffAt (isOpen_ball.mem_nhds (W s hs))).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (yD s))
  obtain ⟨w,hw,eq⟩ := exists_hasDerivAt_eq_slope f (fun s=>graphDir (endUnitAxis j) u (Y s)) t₀
    (fun s hs=>(F s hs).continuousAt.continuousWithinAt)
    (fun s hs=>F s (Ioo_subset_Icc_self hs))
  have xd : x∈ball z R := closedBall_subset_ball (by linarith only [t₀,buf]) hx
  have g (s : ℝ) (hs : s∈Ioo 0 t) : ‖x-Y s‖≤t := by
    rw [show x-Y s=-(s • endUnitAxis j) by unfold Y; abel,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hs.1,ax,mul_one]
    exact hs.2.le
  have D := actualGraph_classical_rows_on_convex_hessian_controls_slopes (ball z R) (ball z R)
    isOpen_ball Subset.rfl (convex_ball _ _) u uC K K₀ H j x xd (Y w) (W w (Ioo_subset_Icc_self hw))
  have e' : |graphDir (endUnitAxis j) u (Y w)|≤2*M/t := by
    rw [eq,sub_zero,abs_div,abs_of_pos t₀]
    have b : |f t-f 0|≤M+M := (abs_sub _ _).trans
      (add_le_add (U _ (W t ⟨t₀.le,le_rfl⟩)) (U _ (W 0 ⟨le_rfl,t₀.le⟩)))
    exact div_le_div_of_nonneg_right (by linarith only [b]) t₀.le
  calc
    |graphDir (endUnitAxis j) u x| =
        |(graphDir (endUnitAxis j) u x-graphDir (endUnitAxis j) u (Y w))+
          graphDir (endUnitAxis j) u (Y w)| := congrArg abs (by ring)
    _ ≤ |graphDir (endUnitAxis j) u x-graphDir (endUnitAxis j) u (Y w)|+
          |graphDir (endUnitAxis j) u (Y w)| := abs_add_le _ _
    _ ≤ 2*M/t+3*K*t := by
      have b := D.trans (mul_le_mul_of_nonneg_left (g w hw) (show 0≤3*K by positivity))
      linarith only [b,e']

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_classical_rows_on_convex_hessian_controls_slopes
#print axioms EMClassification.Tod4.actualGraph_slope_increment_price_from_original_sup
