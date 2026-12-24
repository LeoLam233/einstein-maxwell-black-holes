import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_LOCALIZED_HOLDER_EXTENSION_R3
import TOD4_SCHAUDER_ACTUAL_COMPACT_SMOOTH_HOLDER_R3

/-! A fixed smooth written cutoff has a true global Hölder
bound. Compactness pays the derivative on its own support;
outside it the ordinary derivative vanishes exactly. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric
open scoped Topology ContDiff
noncomputable section

theorem actualFilling_true_smooth_compact_mask_global_Holder
    (f : SpaceModel→ℝ) (F : ContDiff ℝ 1 f) (K : HasCompactSupport f)
    (α : ℝ) (α₀ : 0<α) (α₁ : α≤1) :
    ∃ C≥0,actualNewtonScalarHolderBound α C f := by
  let B := fun x=>|f x|+‖fderiv ℝ f x‖
  have Bc : Continuous B := F.continuous.abs.add (F.continuous_fderiv (by norm_num)).norm
  obtain ⟨M,HM⟩ := K.bddAbove_image (Bc.continuousOn)
  let C := max M 0
  have C₀ : 0≤C := le_max_right _ _
  have d (x : SpaceModel) : B x≤C := by
    by_cases h : x∈tsupport f
    · exact (HM (mem_image_of_mem B h)).trans (le_max_left _ _)
    · have zero : f=ᶠ[𝓝 x] (fun _=>0) :=
        ((isClosed_tsupport f).isOpen_compl.eventually_mem h).mono
          (fun y hy=>image_eq_zero_of_notMem_tsupport hy)
      have Dz : fderiv ℝ f x=0 := zero.fderiv_eq.trans (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv
      change |f x|+‖fderiv ℝ f x‖≤C
      rw [image_eq_zero_of_notMem_tsupport h,Dz,abs_zero,norm_zero,add_zero]
      exact C₀
  have S (x : SpaceModel) : |f x|≤C := (le_add_of_nonneg_right (norm_nonneg _)).trans (d x)
  have Ds (x : SpaceModel) : ‖fderiv ℝ f x‖≤C := (le_add_of_nonneg_left (abs_nonneg _)).trans (d x)
  refine ⟨2*C,by positivity,fun x=>(S x).trans (by linarith only [C₀]),?_⟩
  intro x y
  by_cases h : ‖x-y‖≤1
  · have Z : |f x-f y|≤C*‖x-y‖ := by
      rw [←Real.norm_eq_abs]
      exact Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun q (_ : q∈(univ : Set SpaceModel))=>F.differentiable (by norm_num) q)
        (fun q _=>Ds q) convex_univ (mem_univ y) (mem_univ x)
    have P := actualGraph_norm_le_fractional_power_on_small_scale ‖x-y‖ α
      (norm_nonneg _) h α₀ α₁
    exact (Z.trans (mul_le_mul_of_nonneg_left P C₀)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [C₀]) (Real.rpow_nonneg (norm_nonneg _) _))
  · have Y : 1≤‖x-y‖^α := Real.one_le_rpow (le_of_lt (lt_of_not_ge h)) α₀.le
    calc
      _ ≤ |f x|+|f y| := abs_sub _ _
      _ ≤ C+C := add_le_add (S x) (S y)
      _ = 2*C := by ring
      _ ≤ (2*C)*‖x-y‖^α := by simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left Y (mul_nonneg (by norm_num : (0:ℝ)≤2) C₀))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_true_smooth_compact_mask_global_Holder