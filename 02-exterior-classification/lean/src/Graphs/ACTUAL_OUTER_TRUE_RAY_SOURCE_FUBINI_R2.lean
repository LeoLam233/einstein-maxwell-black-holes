import TOD4_GRAPH_ACTUAL_OUTER_RAY_MOVED_KERNEL_FUBINI_R2
import TOD4_GRAPH_ACTUAL_OUTER_FIXED_RAY_AVERAGE_MEAN_R2

/-! The original affine comparison on a Cartesian ball uses one
genuine product measure. This eliminates the need to assume that
the source ray pairing is integrable or to commute improper
integrals at t=0. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

theorem actualOuterHeight_original_ray_fixed_time_receiving_kernel
    (U : Set SpaceModel) (Um : MeasurableSet U)
    (x : SpaceModel) (t : ℝ) (T : 0<t) (g : SpaceModel→ℝ) :
    (∫ y in U,‖y-x‖*g (actualOuterHeightRayMap x t y))=
      ∫ z,actualOuterHeightRayMovedKernel U x g (z,t) := by
  let V := actualOuterHeightRayMap x t '' U
  have Vm : MeasurableSet V := actualOuterHeight_original_ray_fixed_t_image_is_measurable U Um x t T
  have E : (fun z=>actualOuterHeightRayMovedKernel U x g (z,t))=
      V.indicator (fun z=>(t^4)⁻¹*(‖z-x‖*g z)) := by
    funext z
    have E := actualOuterHeight_original_ray_mobile_image_iff_same_inverse U x z t T
    unfold actualOuterHeightRayMovedKernel
    by_cases Z : z∈V
    · rw [indicator_of_mem Z,indicator_of_mem
        (show (z,t)∈{q : SpaceModel×ℝ | actualOuterHeightRayInverse x q.2 q.1∈U} from E.mp Z)]
      dsimp
      rw [div_eq_mul_inv]
      ring
    · rw [indicator_of_notMem Z,indicator_of_notMem
        (show (z,t)∉{q : SpaceModel×ℝ | actualOuterHeightRayInverse x q.2 q.1∈U}
          from fun h=>Z (E.mpr h))]
  rw [E,integral_indicator Vm,integral_const_mul]
  exact actualOuterHeight_original_ray_fixed_t_exact_Haar U Um x t T Vm g

theorem actualOuterHeight_same_true_rays_have_bounded_source_double_integral
    (U : Set SpaceModel) (Um : MeasurableSet U) (Uf : (volume : Measure SpaceModel) U<⊤)
    (x : SpaceModel) (L : ℝ) (L0 : 0<L) (size : ∀ y∈U,‖y-x‖≤L)
    (g : SpaceModel→ℝ) (G : Measurable g) (pos : ∀ z,0≤g z)
    (M : ℝ) (_M0 : 0≤M) (bd : ∀ z,g z≤M)
    (IK : Integrable (fun z=>((‖z-x‖)^2)⁻¹*g z)) :
    IntegrableOn (fun y=> ∫ t in Ioc (0:ℝ) 1, ‖y-x‖*g (actualOuterHeightRayMap x t y)) U volume ∧
    (∫ y in U, ∫ t in Ioc (0:ℝ) 1, ‖y-x‖*g (actualOuterHeightRayMap x t y))≤
      L^3/3*(∫ z,((‖z-x‖)^2)⁻¹*g z) := by
  let μ := (volume : Measure SpaceModel).restrict U
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let J := fun p : SpaceModel×ℝ=>‖p.1-x‖*g (actualOuterHeightRayMap x p.2 p.1)
  let : IsFiniteMeasure μ := ⟨by simpa only [μ,Measure.restrict_apply_univ] using Uf⟩
  let : IsFiniteMeasure ν := ⟨by
    unfold ν
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hSrc : Measurable (fun p : SpaceModel×ℝ=>actualOuterHeightRayMap x p.2 p.1) := by
    unfold actualOuterHeightRayMap
    exact measurable_const.add (measurable_snd.smul (measurable_fst.sub measurable_const))
  have hM : Measurable J :=
    (measurable_fst.sub measurable_const).norm.mul (G.comp hSrc)
  have supp : ∀ᵐ p ∂(μ.prod ν),p.1∈U :=
    (Measure.ae_prod_iff_ae_ae (Um.preimage measurable_fst)).mpr
      ((ae_restrict_mem Um).mono (fun y Y=>Eventually.of_forall (fun _ : ℝ=>Y)))
  have IJ : Integrable J (μ.prod ν) := (integrable_const (L*M)).mono' hM.aestronglyMeasurable (by
    filter_upwards [supp] with p P
    change ‖‖p.1-x‖*g (actualOuterHeightRayMap x p.2 p.1)‖≤L*M
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (pos _))]
    exact mul_le_mul (size _ P) (bd _) (pos _) L0.le)
  have H : (∫ y,∫ t,J (y,t) ∂ν ∂μ)=(∫ t,(∫ y,J (y,t) ∂μ) ∂ν) :=
    integral_integral_swap IJ
  have B : (∫ t,(∫ y,J (y,t) ∂μ) ∂ν)=
      ∫ t,(∫ z,actualOuterHeightRayMovedKernel U x g (z,t)) ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t T
    exact actualOuterHeight_original_ray_fixed_time_receiving_kernel U Um x t T.1 g
  refine ⟨IJ.integral_prod_left,?_⟩
  change (∫ y,∫ t,J (y,t) ∂ν ∂μ)≤_
  rw [H,B]
  exact (actualOuterHeight_same_moved_ray_has_fubini_and_inverse_square_price U Um x L L0 size g G pos IK).2

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOuterHeight_original_ray_fixed_time_receiving_kernel
#print axioms EMClassification.Tod4.actualOuterHeight_same_true_rays_have_bounded_source_double_integral
