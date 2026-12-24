import integration_tod3.RestActualAnnularHessianAbsorb
import integration_tod3.RestActualAnnularQuadraticHolder

/-! True first and second directional derivatives on the same
annular Cartesian chart. The distance weight converts the
global local Hessian bound into a derivative Lipschitz bound
on each quarter-radius unit chart. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem restSpatial_axis_expansion (v : SpaceModel) :
    (∑ i : Ix3,v i • endUnitAxis i)=v := sum_smul_endUnitAxis v

theorem rest_spatial_deriv_bound_from_actual_slots
    (u : SpaceModel→ℝ) (x : SpaceModel) (M : ℝ) (M0 : 0≤M)
    (P : ∀ i : Ix3,|graphDir (endUnitAxis i) u x|≤M) :
    ‖fderiv ℝ u x‖≤3*M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have E : fderiv ℝ u x v=∑ i : Ix3,v i*graphDir (endUnitAxis i) u x := by
    conv_lhs => rw [←restSpatial_axis_expansion v,map_sum]
    simp only [map_smul,smul_eq_mul,graphDir]
  rw [E,Real.norm_eq_abs]
  refine (rest_abs_finite_sum_le _ (‖v‖*M) ?_).trans_eq ?_
  · intro i
    rw [abs_mul]
    exact mul_le_mul (PiLp.norm_apply_le v i) (P i) (abs_nonneg _) (norm_nonneg _)
  · norm_num
    ring

theorem rest_actual_cartesian_values_Lipschitz
    (u : SpaceModel→ℝ) (U : Set SpaceModel) (UC : Convex ℝ U)
    (hC : ∀ x∈U,DifferentiableAt ℝ u x) (M : ℝ) (M0 : 0≤M)
    (hM : ∀ x∈U,∀ i : Ix3,|graphDir (endUnitAxis i) u x|≤M)
    (x y : SpaceModel) (hx : x∈U) (hy : y∈U) :
    |u x-u y|≤3*M*‖x-y‖ := by
  rw [←Real.norm_eq_abs]
  exact UC.norm_image_sub_le_of_norm_fderiv_le hC
    (fun z hz=>rest_spatial_deriv_bound_from_actual_slots u z M M0 (hM z hz)) hy hx

theorem rest_actual_annular_quarter_subscale
    (z x y : SpaceModel) (hx : x∈ball z 1) (hy : y∈ball (0:SpaceModel) 1) :
    let d := restAnnularBoundaryDistance z x
    restScaledAnnularMap x (restAnnularQuarterRadius z x) y∈ball x (d/2) := by
  let d := restAnnularBoundaryDistance z x
  have d0 : 0<d := sub_pos.mpr (mem_ball.mp hx)
  have E := rest_scaled_annular_maps_ball x (restAnnularQuarterRadius z x) 1 (by
    unfold restAnnularQuarterRadius
    exact div_pos d0 (by norm_num)) hy
  refine ball_subset_ball (show restAnnularQuarterRadius z x*1≤d/2 by
    simp only [mul_one,restAnnularQuarterRadius]
    change d/4≤d/2
    linarith only [d0]) E

theorem rest_actual_annular_inner_ball_distance
    (z x u : SpaceModel) (hx : x∈ball z 1)
    (hu : u∈ball x (restAnnularBoundaryDistance z x/2)) :
    u∈ball z 1 ∧ restAnnularBoundaryDistance z x/2≤restAnnularBoundaryDistance z u := by
  have dx := mem_ball.mp hx
  have du := mem_ball.mp hu
  have D := dist_triangle u x z
  have D1 : dist u z<1 := by unfold restAnnularBoundaryDistance at du; linarith only [D,dx,du]
  exact ⟨mem_ball.mpr D1,by unfold restAnnularBoundaryDistance at du ⊢; linarith only [D,du]⟩

theorem rest_actual_annular_rescaled_distance
    (x y y' : SpaceModel) (ρ : ℝ) (ρ0 : 0≤ρ) :
    ‖restScaledAnnularMap x ρ y-restScaledAnnularMap x ρ y'‖=ρ*‖y-y'‖ := by
  unfold restScaledAnnularMap
  rw [add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ρ0]

theorem rest_actual_annular_jet_Lipschitz_at_quarter_scale
    {I : Type*} [Fintype I] (u : I→SpaceModel→ℝ) (z : SpaceModel)
    (hC : ∀ i,ContDiffOn ℝ 2 (u i) (ball z 2))
    (S : ℝ) (S0 : 0≤S)
    (hS : ∀ y∈ball z 1,restAnnularBoundaryDistance z y*restCombinedFieldHessianSize u y≤S)
    (x : SpaceModel) (hx : x∈ball z 1) (i : I) (a : Ix3)
    (y y' : SpaceModel) (hy : y∈ball 0 1) (hy' : y'∈ball 0 1) :
    let φ := restScaledAnnularMap x (restAnnularQuarterRadius z x)
    |graphDir (endUnitAxis a) (u i) (φ y)-graphDir (endUnitAxis a) (u i) (φ y')|≤2*S*‖y-y'‖ := by
  let d := restAnnularBoundaryDistance z x
  let ρ := restAnnularQuarterRadius z x
  let φ := restScaledAnnularMap x ρ
  let U := ball x (d/2)
  let w := graphDir (endUnitAxis a) (u i)
  have d0 : 0<d := sub_pos.mpr (mem_ball.mp hx)
  have ρ0 : 0≤ρ := (div_pos d0 (show (0:ℝ)<4 by norm_num)).le
  have D (t : SpaceModel) (ht : t∈U) :
      t∈ball z 1 ∧ d/2≤restAnnularBoundaryDistance z t :=
    rest_actual_annular_inner_ball_distance z x t hx ht
  have S' (t : SpaceModel) (ht : t∈U) :
      restCombinedFieldHessianSize u t≤2*S/d := by
    have Q := (mul_le_mul_of_nonneg_right (D t ht).2 (rest_combined_field_Hessian_size_nonneg u t)).trans
      (hS t (D t ht).1)
    apply (le_div_iff₀ d0).mpr
    linarith only [Q]
  have hW (t : SpaceModel) (ht : t∈U) : DifferentiableAt ℝ w t := by
    have ht2 := ball_subset_ball (by norm_num : (1:ℝ)≤2) (D t ht).1
    have H := actualGraph_axis_derivative_local_regular (ball z 2) isOpen_ball a (u i) 1
      (by norm_num; exact hC i)
    exact ((H t ht2).contDiffAt (isOpen_ball.mem_nhds ht2)).differentiableAt (by norm_num)
  have hSlot (t : SpaceModel) (ht : t∈U) (b : Ix3) :
      |graphDir (endUnitAxis b) w t|≤2*S/d := by
    change |graphCoreHessian (u i) t b a|≤2*S/d
    have H := actualGraph_fullHessian_size_bounds_slot (u i) t b a
    have L : actualGraphFullHessianSize (u i) t≤restCombinedFieldHessianSize u t := by
      have N (j : I) : 0≤actualGraphFullHessianSize (u j) t := by
        unfold actualGraphFullHessianSize
        exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _))
      unfold restCombinedFieldHessianSize
      exact Finset.single_le_sum (fun j _=>N j) (Finset.mem_univ i)
    exact (H.trans L).trans (S' t ht)
  have M := rest_actual_cartesian_values_Lipschitz w U (convex_ball _ _) hW (2*S/d)
    (by positivity) hSlot (φ y) (φ y')
    (rest_actual_annular_quarter_subscale z x y hx hy) (rest_actual_annular_quarter_subscale z x y' hx hy')
  rw [rest_actual_annular_rescaled_distance x y y' ρ ρ0] at M
  change |w (φ y)-w (φ y')|≤_
  have J : 3*(2*S/d)*(ρ*‖y-y'‖)=(3/2:ℝ)*S*‖y-y'‖ := by
    change 3*(2*S/d)*(d/4*‖y-y'‖)=_
    field_simp [d0.ne']
    ring
  rw [J] at M
  exact M.trans (by linarith only [mul_nonneg S0 (norm_nonneg (y-y'))])

#print axioms rest_spatial_deriv_bound_from_actual_slots
#print axioms rest_actual_annular_jet_Lipschitz_at_quarter_scale
end
end EMClassification.Tod3.RestHarmonic