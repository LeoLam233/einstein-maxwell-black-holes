import TOD4_SCHAUDER_ACTUAL_INTERPOLATION_HOLDER_R2
import TOD4_SCHAUDER_ACTUAL_SCALED_PHYSICAL_PREPARE_R5
import TOD4_GRAPH_APPENDIX_ACTUAL_HOLDER_LOCAL_L2
import TOD4_GRAPH_APPENDIX_ACTUAL_READ_C1_SLOPES_R4

/-! Smooth members of the real approximating family pay their normalized
lower Hölder terms by the original height and at most
`t^(1-α)` times the actual normalized Hessian. No auxiliary lower
Hölder constants of the family are assumed. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

theorem actualGraph_Holder_from_native_slope_bound_and_height
    (Ω : Opens SpaceModel) (cv : Convex ℝ (Ω : Set SpaceModel))
    (u : SpaceModel→ℝ) (h : ContDiffOn ℝ 1 u Ω) (α M V : ℝ)
    (α₀ : 0<α) (α₁ : α≤1) (M₀ : 0≤M) (V₀ : 0≤V)
    (bu : ∀ x∈Ω,|u x|≤M)
    (bv : ∀ x∈Ω,∀ i : Ix3,|graphDir (endUnitAxis i) u x|≤V) :
    ActualGraphLocalScalarHolderBound Ω α (2*M+3*V) u := by
  have w (x : SpaceModel) (hx : x∈Ω) : ‖fderiv ℝ u x‖≤3*V := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    conv_lhs => rw [←sum_smul_endUnitAxis y,map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Ix3,‖y‖*V := by
        apply Finset.sum_le_sum
        intro i _
        rw [map_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
        exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i)
          (bv x hx i) (abs_nonneg _) (norm_nonneg _)
      _ = _ := by simp; ring
  refine ⟨fun x hx=>(bu x hx).trans (by linarith only [M₀,V₀]),?_⟩
  intro x hx y hy
  have hD (p : SpaceModel) (hp : p∈Ω) : DifferentiableAt ℝ u p :=
    ((h.contDiffAt (Ω.isOpen.mem_nhds hp)).differentiableAt (by simp))
  have d := Convex.norm_image_sub_le_of_norm_fderiv_le hD w cv hy hx
  rw [Real.norm_eq_abs] at d
  by_cases s : ‖x-y‖≤1
  · have t := actualGraph_norm_le_fractional_power_on_small_scale ‖x-y‖ α (norm_nonneg _) s α₀ α₁
    exact (d.trans (mul_le_mul_of_nonneg_left t (by positivity))).trans
      (mul_le_mul_of_nonneg_right (by linarith only [M₀]) (Real.rpow_nonneg (norm_nonneg _) _))
  · have r : 1≤‖x-y‖^α := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one (le_of_not_ge s) α₀.le
    calc
      |u x-u y| ≤ |u x|+|u y| := abs_sub _ _
      _ ≤ 2*M := by linarith only [bu x hx,bu y hy]
      _ ≤ (2*M+3*V)*‖x-y‖^α :=
        (show 2*M≤2*M+3*V by linarith only [V₀]).trans (le_mul_of_one_le_right (by positivity) r)

set_option maxHeartbeats 950000 in
theorem actualGraph_native_normalized_height_and_slope_holder_prices
    (α t M K : ℝ) (α₀ : 0<α) (α₁ : α≤1) (t₀ : 0<t) (t₁ : t≤1/2)
    (M₀ : 0≤M) (K₀ : 0≤K) (u : SpaceModel→ℝ)
    (uc : ContDiffOn ℝ 2 u (ball (0:SpaceModel) 3))
    (bu : ∀ x∈ball (0:SpaceModel) 3,|u x|≤M)
    (bw : ∀ x∈ball (0:SpaceModel) 3,∀ i j,|graphCoreHessian u x i j|≤K) :
    let Ω := actualGraphAffineBall (0:SpaceModel) 2
    let v := fun j=>graphDir (endUnitAxis j) u
    let V := 4*(M/(t*t^α))+6*(K*t^(1-α))
    ActualGraphLocalScalarHolderBound Ω α (2*M+3*V) u ∧
    ∀ j,ActualGraphLocalScalarHolderBound Ω α V (v j) := by
  intro Ω v V
  have B : ∀ j,ActualGraphLocalScalarHolderBound (closedBall (0:SpaceModel) 2) α V (v j) :=
    actualGraph_classical_slope_full_holder_from_original_sup 0 2 3 t α M K t₀
      (by linarith only [t₁]) (by linarith only [t₁]) α₀ α₁ M₀ K₀ u uc bu bw
  have V₀ : 0≤V := by dsimp only [V]; positivity
  have W (j : Ix3) : ActualGraphLocalScalarHolderBound Ω α V (v j) :=
    actualGraph_local_Holder_mono_domain Ω _ ball_subset_closedBall α V _ (B j)
  exact ⟨actualGraph_Holder_from_native_slope_bound_and_height Ω (convex_ball _ _) u
    ((uc.of_le (by norm_num : (1:WithTop ENat)≤2)).mono (ball_subset_ball (by norm_num))) α M V α₀ α₁ M₀ V₀
    (fun x hx=>bu x (ball_subset_ball (by norm_num) hx)) (fun x hx i=>(W i).1 x hx),W⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_Holder_from_native_slope_bound_and_height
#print axioms EMClassification.Tod4.actualGraph_native_normalized_height_and_slope_holder_prices
