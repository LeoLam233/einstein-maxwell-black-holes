import TOD4_GRAPH_ACTUAL_OUTER_BALL_RAY_AVERAGING_HAAR_R3

/-! The actual chart ray from x to y reads the original
Fréchet derivative, in the original displacement, before
the ray parameter is integrated. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualOuterHeight_same_graph_segment_actual_derivative
    (w : SpaceModel→ℝ) (x y : SpaceModel) (t : ℝ)
    (D : DifferentiableAt ℝ w (actualOuterHeightRayMap x t y)) :
    HasDerivAt (fun s=>w (actualOuterHeightRayMap x s y))
      (fderiv ℝ w (actualOuterHeightRayMap x t y) (y-x)) t := by
  have R : HasDerivAt (fun s : ℝ=>actualOuterHeightRayMap x s y) (y-x) t := by
    simpa only [id_eq,one_smul,actualOuterHeightRayMap] using
      (((hasDerivAt_id t).smul_const (y-x)).const_add x)
  exact D.hasFDerivAt.comp_hasDerivAt t R

theorem actualOuterHeight_true_graph_difference_from_own_radial_gradient
    (U O : Set SpaceModel) (Uc : Convex ℝ U) (Oo : IsOpen O) (inc : U⊆O)
    (w : SpaceModel→ℝ) (W : ContDiffOn ℝ 1 w O)
    (x : SpaceModel) (X : x∈U) (y : SpaceModel) (Y : y∈U) :
    |w y-w x| ≤ ∫ t : ℝ in 0..1, ‖y-x‖*‖fderiv ℝ w (actualOuterHeightRayMap x t y)‖ := by
  let A : ℝ→SpaceModel := fun t=>actualOuterHeightRayMap x t y
  have T (t : ℝ) (R : t∈Icc (0:ℝ) 1) : A t∈O := by
    apply inc
    rw [show A t=(1-t) • x + t • y by
      unfold A actualOuterHeightRayMap
      rw [smul_sub,sub_smul,one_smul]
      abel]
    exact Uc X Y (sub_nonneg.mpr R.2) R.1 (sub_add_cancel 1 t)
  have C : Continuous A := by
    unfold A actualOuterHeightRayMap
    fun_prop
  have Cs : ContinuousOn (fun t=>fderiv ℝ w (A t)) (Icc (0:ℝ) 1) :=
    ((W.fderiv_of_isOpen Oo (m:=0) (by simp)).continuousOn.comp C.continuousOn T)
  have Cw : ContinuousOn (fun t=>fderiv ℝ w (A t) (y-x)) (Icc (0:ℝ) 1) :=
    Cs.clm_apply continuousOn_const
  have Ct : ContinuousOn (fun t=>‖y-x‖*‖fderiv ℝ w (A t)‖) (Icc (0:ℝ) 1) :=
    continuousOn_const.mul Cs.norm
  have u : uIcc (0:ℝ) 1=Icc (0:ℝ) 1 := uIcc_of_le zero_le_one
  have N : IntervalIntegrable (fun t=>fderiv ℝ w (A t) (y-x)) volume 0 1 :=
    (u.symm ▸ Cw).intervalIntegrable
  have B : IntervalIntegrable (fun t=>‖y-x‖*‖fderiv ℝ w (A t)‖) volume 0 1 :=
    (u.symm ▸ Ct).intervalIntegrable
  have D (t : ℝ) (V : t∈uIcc (0:ℝ) 1) :
      HasDerivAt (w ∘ A) (fderiv ℝ w (A t) (y-x)) t := by
    have Q := T t (u ▸ V)
    exact actualOuterHeight_same_graph_segment_actual_derivative w x y t
      ((W.contDiffAt (Oo.mem_nhds Q)).differentiableAt one_ne_zero)
  have FTC := intervalIntegral.integral_eq_sub_of_hasDerivAt D N
  have A₀ : A 0=x := by simp [A,actualOuterHeightRayMap]
  have A₁ : A 1=y := by
    unfold A actualOuterHeightRayMap
    rw [one_smul]
    abel
  change _=w (A 1)-w (A 0) at FTC
  rw [A₁,A₀] at FTC
  rw [←FTC,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  have K := norm_integral_le_integral_norm
    (μ:=(volume : Measure ℝ).restrict (Ioc 0 1))
    (fun t=>fderiv ℝ w (A t) (y-x))
  have I : IntegrableOn (fun t=>‖fderiv ℝ w (A t) (y-x)‖) (Ioc (0:ℝ) 1) :=
    N.1.norm
  have J : IntegrableOn (fun t=>‖y-x‖*‖fderiv ℝ w (A t)‖) (Ioc (0:ℝ) 1) :=
    B.1
  have M := integral_mono_ae I J (Eventually.of_forall (fun t=>by
    change ‖fderiv ℝ w (A t) (y-x)‖ ≤ ‖y-x‖*‖fderiv ℝ w (A t)‖
    rw [mul_comm]
    exact ContinuousLinearMap.le_opNorm _ _))
  rw [Real.norm_eq_abs] at K
  exact K.trans M

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOuterHeight_same_graph_segment_actual_derivative
#print axioms EMClassification.Tod4.actualOuterHeight_true_graph_difference_from_own_radial_gradient
