import integration_tod3.RestNewtonActualSameFieldRates
import TOD4_SCHAUDER_NEWTON_ACTUAL_ENERGY_CUTOFF_GERM_R3

/-! The actual written exterior field has an inner cutoff fill.
It does not add a physical equation in the removed core: the
same original field and all relevant spatial derivatives are
recovered as exact germs far out, and only a compact bound
is spent on the new interior Laplacian source. -/
namespace EMClassification.Tod3.RestNewton
open Set Filter Metric MeasureTheory Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def restOuterFilledTail (R : ℝ) (w : SpaceModel→ℝ) : SpaceModel→ℝ :=
  fun y=>(1-actualNewtonEnergyScaledCut R y)*w y

theorem rest_actual_outer_filled_tail_same_germ
    (R : ℝ) (R0 : 0<R) (w : SpaceModel→ℝ) (x : SpaceModel) (h : 2*R<‖x‖) :
    restOuterFilledTail R w=ᶠ[𝓝 x] w := by
  have E := actualNewton_energy_cut_germ_zero R R0 x h
  filter_upwards [E] with y hy
  change actualNewtonEnergyScaledCut R y=0 at hy
  simp only [restOuterFilledTail,hy,sub_zero,one_mul]

theorem rest_actual_outer_filled_tail_smooth
    (S R : ℝ) (R0 : 0<R) (hSR : S<R) (w : SpaceModel→ℝ)
    (hw : ContDiffOn ℝ ∞ w {y|S<‖y‖}) :
    ContDiff ℝ ∞ (restOuterFilledTail R w) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : ‖x‖<R
  · have E : restOuterFilledTail R w=ᶠ[𝓝 x] (fun _=>0) := by
      filter_upwards [actualNewton_energy_cut_germ_one R R0 x h] with y hy
      change actualNewtonEnergyScaledCut R y=1 at hy
      simp only [restOuterFilledTail,hy,sub_self,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq E
  · have U : IsOpen {y : SpaceModel|S<‖y‖} := isOpen_lt continuous_const continuous_norm
    have q : x∈{y : SpaceModel|S<‖y‖} := hSR.trans_le (le_of_not_gt h)
    exact (contDiffAt_const.sub (actualNewton_energy_scaled_cut_smooth_and_compact R0).1.contDiffAt).mul
      ((hw x q).contDiffAt (U.mem_nhds q))

theorem rest_actual_outer_filled_same_Laplacian
    (R : ℝ) (R0 : 0<R) (w : SpaceModel→ℝ) (x : SpaceModel) (h : 2*R<‖x‖) :
    graphCoreLaplacian (restOuterFilledTail R w) x=graphCoreLaplacian w x := by
  have U : IsOpen {y : SpaceModel|2*R<‖y‖} := isOpen_lt continuous_const continuous_norm
  have E (i : Ix3) : graphDir (endUnitAxis i) (restOuterFilledTail R w)=ᶠ[𝓝 x] graphDir (endUnitAxis i) w := by
    filter_upwards [U.mem_nhds (show x∈{y : SpaceModel|2*R<‖y‖} from h)] with y hy
    unfold graphDir
    rw [(rest_actual_outer_filled_tail_same_germ R R0 w y hy).fderiv_eq]
  unfold graphCoreLaplacian graphCoreHessian
  apply Finset.sum_congr rfl
  intro i _
  change fderiv ℝ (graphDir (endUnitAxis i) (restOuterFilledTail R w)) x (endUnitAxis i)=
    fderiv ℝ (graphDir (endUnitAxis i) w) x (endUnitAxis i)
  rw [(E i).fderiv_eq]

theorem rest_actual_whole_weight_from_continuous_finite_core
    (f : SpaceModel→ℝ) (fc : Continuous f)
    (T p B : ℝ) (T1 : 1≤T) (p0 : 0≤p) (B0 : 0≤B)
    (far : ∀ x,T<‖x‖→ |f x|≤B*‖x‖^(-p)) :
    ∃ C≥0,∀ x,|f x|≤C*(1+‖x‖)^(-p) := by
  let W := fun x : SpaceModel=>|f x| * (1+‖x‖)^p
  have Wc : Continuous W := fc.abs.mul ((continuous_const.add continuous_norm).rpow_const
    (fun x=>Or.inl (by positivity : (1+‖x‖:ℝ)≠0)))
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:SpaceModel) T).bddAbove_image Wc.continuousOn
  let C := max K (B*(2:ℝ)^p)
  have C0 : 0≤C := (mul_nonneg B0 (Real.rpow_nonneg (by norm_num) _)).trans (le_max_right _ _)
  refine ⟨C,C0,fun x=>?_ ⟩
  have c : W x≤C := by
    by_cases h : ‖x‖≤T
    · have P : x∈closedBall (0:SpaceModel) T := by simpa only [mem_closedBall,dist_zero_right] using h
      exact (hK (mem_image_of_mem W P)).trans (le_max_left _ _)
    · have y := lt_of_not_ge h
      have x1 := T1.trans y.le
      have x0 := zero_lt_one.trans_le x1
      have Hr : (1+‖x‖)^p≤(2*‖x‖)^p := Real.rpow_le_rpow (by positivity) (by linarith only [x1]) p0
      have V : ‖x‖^(-p)*‖x‖^p=1 := by rw [←Real.rpow_add x0,neg_add_cancel,Real.rpow_zero]
      calc
        _≤(B*‖x‖^(-p))*((2*‖x‖)^p) :=
          mul_le_mul (far x y) Hr (by positivity) (by positivity)
        _=B*(2:ℝ)^p := by
          rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) x0.le]
          calc
            _=B*(2:ℝ)^p*(‖x‖^(-p)*‖x‖^p) := by ring
            _=_ := by rw [V,mul_one]
        _≤C := le_max_right _ _
  rw [Real.rpow_neg (by positivity : 0≤(1+‖x‖:ℝ)),←div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mpr c

theorem rest_actual_outer_filled_Laplacian_source_same_decay
    (w : SpaceModel→ℝ) (S R p B : ℝ) (R1 : 1≤R) (hSR : S<R) (p0 : 0≤p)
    (B0 : 0≤B) (hw : ContDiffOn ℝ ∞ w {y|S<‖y‖})
    (hf : ∀ x,2*R<‖x‖→|graphCoreLaplacian w x|≤B*‖x‖^(-p)) :
    ∃ C≥0,∀x,|graphCoreLaplacian (restOuterFilledTail R w) x|≤C*(1+‖x‖)^(-p) := by
  let W := restOuterFilledTail R w
  have R0 : 0<R := zero_lt_one.trans_le R1
  have WC : ContDiff ℝ ∞ W := rest_actual_outer_filled_tail_smooth S R R0 hSR w hw
  have fC : Continuous (graphCoreLaplacian W) := by
    unfold graphCoreLaplacian
    simp only [Fin.sum_univ_three]
    exact (((graphCoreHessian_smooth W WC 0 0).continuous.add
      (graphCoreHessian_smooth W WC 1 1).continuous).add (graphCoreHessian_smooth W WC 2 2).continuous)
  exact rest_actual_whole_weight_from_continuous_finite_core _ fC (2*R) p B
    (by linarith only [R1]) p0 B0 (fun x h=>by
      change |graphCoreLaplacian (restOuterFilledTail R w) x|≤_
      rw [rest_actual_outer_filled_same_Laplacian R R0 w x h]
      exact hf x h)

#print axioms rest_actual_outer_filled_tail_smooth
#print axioms rest_actual_outer_filled_same_Laplacian
#print axioms rest_actual_outer_filled_Laplacian_source_same_decay
end
end EMClassification.Tod3.RestNewton
