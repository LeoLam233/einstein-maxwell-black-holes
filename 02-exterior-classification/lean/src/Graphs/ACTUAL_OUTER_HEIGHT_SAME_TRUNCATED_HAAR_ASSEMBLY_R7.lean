import TOD4_GRAPH_ACTUAL_OUTER_TRUE_LIPSCHITZ_FIRST_VARIATION_R5
import TOD4_GRAPH_ACTUAL_OUTER_TRUE_RAY_SOURCE_FUBINI_R2
import TOD4_GRAPH_ACTUAL_OUTER_TRUE_FULL_INVERSE_SQUARE_KERNEL_R3
import TOD4_GRAPH_ACTUAL_OUTER_HEIGHT_FROM_SAME_RAY_AND_ENERGY_R2

/-! Original outer height estimate for one true maximal-graph
truncation and its actual gradient on the convex filled ball.
Only the original gradient on the ball is charged; the result
does not require global L² of any arbitrary Lipschitz extension. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology
noncomputable section

theorem actualOuterHeight_same_truncated_Haar_mean_with_its_actual_energy
    (U : Set SpaceModel) (Uc : Convex ℝ U) (Um : MeasurableSet U)
    (volumeFinite : (volume : Measure SpaceModel) U<⊤)
    (volumePositive : 0<(volume : Measure SpaceModel).real U)
    (u w : SpaceModel→ℝ) {M : NNReal} (Lip : LipschitzWith M w)
    (B L E : ℝ) (B0 : 0≤B) (L0 : 0<L) (E0 : 0≤E)
    (height : EqOn w (actualOuterSignedHeightTruncation B u) U)
    (x₀ : SpaceModel) (X₀ : x₀∈U) (w₀ : w x₀=0)
    (diam : ∀ x∈U,∀ y∈U,‖y-x‖≤L)
    (wI : IntegrableOn w U volume)
    (Iw : IntegrableOn (fun y=>‖fderiv ℝ w y‖^2) U volume)
    (en : (∫ y in U,‖fderiv ℝ w y‖^2)≤E^2) :
    ∀ x∈U, |u x|≤B+2*(L^3/3/(volume : Measure SpaceModel).real U)*
      ((M:ℝ)*graphUnitAreaPrice+Real.sqrt graphUnitAreaPrice*E) := by
  let g := U.indicator (fun z=>‖fderiv ℝ w z‖)
  let m := actualOuterGraphBallMean U w
  let C := L^3/3/(volume : Measure SpaceModel).real U
  have gm : Measurable g := (measurable_fderiv ℝ w).norm.indicator Um
  have g0 (z : SpaceModel) : 0≤g z := indicator_nonneg (fun _ _=>norm_nonneg _) _
  have gTop (z : SpaceModel) : |g z|≤(M:ℝ) := by
    rw [abs_of_nonneg (g0 z)]
    by_cases Z : z∈U
    · rw [show g z=‖fderiv ℝ w z‖ from indicator_of_mem Z _]
      exact norm_fderiv_le_of_lipschitz (𝕜:=ℝ) Lip
    · rw [show g z=0 from indicator_of_notMem Z _]
      exact M.property
  have eq : (fun z=>g z^2)=U.indicator (fun z=>‖fderiv ℝ w z‖^2) := by
    funext z
    unfold g
    by_cases Z : z∈U
    · simp only [indicator_of_mem Z]
    · simp only [indicator_of_notMem Z,zero_pow (by decide : 2≠0)]
  have I : Integrable (fun z=>g z^2) := eq.symm ▸ ((integrable_indicator_iff Um).mpr Iw)
  have G : MemLp g 2 volume := (memLp_two_iff_integrable_sq gm.aestronglyMeasurable).mpr I
  have gE : (∫ y,g y^2)≤E^2 := by rw [eq,integral_indicator Um]; exact en
  have proof (x : SpaceModel) (X : x∈U) :
      |w x-m|≤C*(∫ z,(graphRadialNear ‖z-x‖+graphRadialFar ‖z-x‖)*|g z|) := by
    let q := fun y : SpaceModel => ∫ t in Ioc (0:ℝ) 1, ‖y-x‖*g (actualOuterHeightRayMap x t y)
    have IK := actualOuterHeight_actual_full_inverse_square_times_same_L2_gradient_integrable g G M gTop x
    have IK' : Integrable (fun z=>((‖z-x‖)^2)⁻¹*g z) :=
      IK.congr (Eventually.of_forall (fun z=>by
        change ((‖z-x‖)^2)⁻¹*|g z|=((‖z-x‖)^2)⁻¹*g z
        rw [abs_of_nonneg (g0 z)]))
    have ⟨Iq,Q⟩ := actualOuterHeight_same_true_rays_have_bounded_source_double_integral U Um
      volumeFinite x L L0 (diam x X) g gm g0 M M.property
      (fun z=>le_trans (le_abs_self _) (gTop z)) IK'
    have qray : ∀ᵐ y ∂((volume : Measure SpaceModel).restrict U),|w x-w y|≤q y := by
      filter_upwards [ae_restrict_of_ae (actualOuterHeight_actual_Lipschitz_height_ray_first_variation w Lip x),
        ae_restrict_mem Um] with y R Y
      apply R.trans_eq
      unfold q
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t T
      have M : actualOuterHeightRayMap x t y∈U := by
        rw [actualOuterHeightRayMap,show x+t • (y-x)=(1-t) • x+t • y by
          rw [smul_sub,sub_smul,one_smul]; abel]
        exact Uc X Y (sub_nonneg.mpr T.2) T.1.le (sub_add_cancel _ _)
      change ‖y-x‖*‖fderiv ℝ w (actualOuterHeightRayMap x t y)‖ =
        ‖y-x‖*g (actualOuterHeightRayMap x t y)
      rw [show g (actualOuterHeightRayMap x t y)=‖fderiv ℝ w (actualOuterHeightRayMap x t y)‖
        from indicator_of_mem M _]
    have A := actualOuterHeight_same_ray_bound_controls_true_ball_mean U w q x
      volumePositive volumeFinite wI Iq qray
    have Q' := A.trans (div_le_div_of_nonneg_right Q volumePositive.le)
    have kernelEq : (fun z=>((‖z-x‖)^2)⁻¹*g z)=ᵐ[(volume : Measure SpaceModel)]
          (fun z=>(graphRadialNear ‖z-x‖+graphRadialFar ‖z-x‖)*|g z|) :=
      (actualOuterHeight_exact_same_full_inverse_square_is_near_far_ae x).mono (fun z Z=>by
        change ((‖z-x‖)^2)⁻¹*g z=(graphRadialNear ‖z-x‖+graphRadialFar ‖z-x‖)*|g z|
        rw [abs_of_nonneg (g0 z)]
        change ((‖z-x‖)^2)⁻¹=graphRadialNear ‖z-x‖+graphRadialFar ‖z-x‖ at Z
        exact congrArg (fun k : ℝ=>k*g z) Z)
    rw [integral_congr_ae kernelEq] at Q'
    dsimp [m,C]
    rw [div_mul_eq_mul_div]
    exact Q'
  have C0 : 0≤C := div_nonneg (div_nonneg (pow_nonneg L0.le _) (by norm_num)) volumePositive.le
  exact actualOuter_height_uniform_from_same_average_and_same_truncated_gradient U x₀ X₀ u w g
    B C M E m B0 C0 M.property E0 height w₀ G gTop gE proof

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOuterHeight_same_truncated_Haar_mean_with_its_actual_energy
