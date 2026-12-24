import integration_tod3.SpinActualPhysicalEndHeight
import integration_tod3.SpinActualPhysicalEndWeight
import integration_tod3.SpinActualNativeArbitraryWeightedCurrent

/-! The global cutoff and weight are paid by the gradient of the
same original end height. On a native three-dimensional metric
chart this uses the actual orthonormal h-frame covector reader. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory SpinClifford PairedGeometry
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

theorem actual_smoothTransition_deriv_uniform :
    ∃ B : ℝ,0≤B ∧ ∀ t : ℝ,|deriv Real.smoothTransition t|≤B := by
  have S : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have C : Continuous (fun t=>|deriv Real.smoothTransition t|) := by
    have G := (S.continuous_fderiv (by simp)).clm_apply (continuous_const (y:=(1:ℝ)))
    exact G.abs
  obtain ⟨x,xI,xmax⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_isMaxOn
    (f:=fun t=>|deriv Real.smoothTransition t|)
    (by exact ⟨0,by norm_num⟩) C.continuousOn
  refine ⟨|deriv Real.smoothTransition x|,abs_nonneg _,fun y=>?_⟩
  by_cases Y : y∈Icc (0:ℝ) 1
  · exact xmax Y
  · have O : y<0 ∨ 1<y := by
      by_contra! H
      exact Y ⟨H.1,H.2⟩
    rcases O with O | O
    · have e : Real.smoothTransition =ᶠ[𝓝 y] (fun _ => 0) := by
        have N : ∀ᶠ s in 𝓝 y,s<0 := gt_mem_nhds O
        exact N.mono (fun _ h=>Real.smoothTransition.zero_of_nonpos h.le)
      have Z := ((hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq e).deriv
      rw [Z,abs_zero]
      exact abs_nonneg _
    · have e : Real.smoothTransition =ᶠ[𝓝 y] (fun _ => 1) := by
        have N : ∀ᶠ s in 𝓝 y,1<s := lt_mem_nhds O
        exact N.mono (fun _ h=>Real.smoothTransition.one_of_one_le h.le)
      have Z := ((hasDerivAt_const y (1:ℝ)).congr_of_eventuallyEq e).deriv
      rw [Z,abs_zero]
      exact abs_nonneg _

def actualSpinTailCutoffSlope (T s : ℝ) : ℝ :=
  -(deriv Real.smoothTransition ((s-T)/T))/T

theorem actual_spin_tail_cutoff_slope (T s : ℝ) :
    HasDerivAt (actualSpinSmoothTailCutoff T) (actualSpinTailCutoffSlope T s) s := by
  let z := fun y : ℝ=>(y-T)/T
  have Z : HasDerivAt z T⁻¹ s := by
    have H := ((hasDerivAt_id s).sub_const T).div_const T
    change HasDerivAt z (1/T) s at H
    simpa only [one_div] using H
  have smooth : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have F : DifferentiableAt ℝ Real.smoothTransition (z s) := smooth.differentiable (by simp) _
  have H := (hasDerivAt_const s (1:ℝ)).sub (F.hasDerivAt.comp s Z)
  change HasDerivAt (actualSpinSmoothTailCutoff T) (0-deriv Real.smoothTransition (z s)*T⁻¹) s at H
  simpa only [actualSpinTailCutoffSlope,z,zero_sub,div_eq_mul_inv,neg_mul] using H

theorem actual_spin_tail_cutoff_slope_has_exact_support (T s : ℝ) (T0 : 0<T)
    (off : s<T ∨ 2*T<s) :
    actualSpinTailCutoffSlope T s=0 := by
  rcases off with left | right
  · have N : ∀ᶠ t in 𝓝 s,t<T := gt_mem_nhds left
    have E : actualSpinSmoothTailCutoff T=ᶠ[𝓝 s] fun _=>1 := N.mono
      (fun t h=>(actual_spin_smooth_tail_cutoff_reads T t T0).2.2.1 h.le)
    exact (actual_spin_tail_cutoff_slope T s).unique
      ((hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq E)
  · have N : ∀ᶠ t in 𝓝 s,2*T<t := lt_mem_nhds right
    have E : actualSpinSmoothTailCutoff T=ᶠ[𝓝 s] fun _=>0 := N.mono
      (fun t h=>(actual_spin_smooth_tail_cutoff_reads T t T0).2.2.2 h.le)
    exact (actual_spin_tail_cutoff_slope T s).unique
      ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq E)

theorem actual_native_smooth_height_frame_scalar_chain
    (h : SpatialCov2) (S : SpaceModel→ℝ) (φ : ℝ→ℝ) (x : SpaceModel) (c : ℝ)
    (ds : DifferentiableAt ℝ S x) (dφ : HasDerivAt φ c (S x)) :
    actualNativeFrameD h (φ ∘ S) x=c • actualNativeFrameD h S x := by
  have e := (dφ.comp_hasFDerivAt x ds.hasFDerivAt).fderiv
  have g : (fun i=>normCutSpatialPartial (φ ∘ S) x i)=
      c • (fun i=>normCutSpatialPartial S x i) := by
    funext i
    unfold normCutSpatialPartial
    rw [e]
    rfl
  unfold actualNativeFrameD
  rw [g]
  simp only [actualNativeFrameCovector,Matrix.mulVec_smul]

theorem actual_native_physical_weight_gradient
    (h : SpatialCov2) (S : SpaceModel→ℝ) (x : SpaceModel)
    (hS : DifferentiableAt ℝ S x) (s0 : 0≤S x) :
    actualNativeFrameD h (actualPhysicalSpinWeight ∘ S) x=
      (-2/(1+S x)^3) • actualNativeFrameD h S x :=
  actual_native_smooth_height_frame_scalar_chain h S actualPhysicalSpinWeight x _
    hS (actual_physical_spinWeight_derivative (S x) s0)

theorem actual_native_physical_cutoff_gradient_price
    (h : SpatialCov2) (S : SpaceModel→ℝ) (x : SpaceModel) (T : ℝ)
    (hS : DifferentiableAt ℝ S x) (T0 : 0<T)
    (B : ℝ) (H : ∀ t,|deriv Real.smoothTransition t|≤B) :
    let v := actualNativeFrameD h (actualSpinSmoothTailCutoff T ∘ S) x
    sq3 v≤(B/T)^2*sq3 (actualNativeFrameD h S x) ∧
      (S x<T ∨ 2*T<S x→v=0) := by
  let c := actualSpinTailCutoffSlope T (S x)
  let u := actualNativeFrameD h S x
  have G := actual_native_smooth_height_frame_scalar_chain h S (actualSpinSmoothTailCutoff T) x c
    hS (actual_spin_tail_cutoff_slope T (S x))
  have cB : |c|≤B/T := by
    unfold c actualSpinTailCutoffSlope
    rw [abs_div,abs_neg,abs_of_pos T0]
    exact (div_le_div_iff_of_pos_right T0).mpr (H _)
  have cb : c^2≤(B/T)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) cB 2
  have hsq : sq3 (c • u)=c^2*sq3 u := by
    simp only [sq3,dot3,Pi.smul_apply,smul_eq_mul]
    ring
  change sq3 (actualNativeFrameD h (actualSpinSmoothTailCutoff T ∘ S) x)≤(B/T)^2*sq3 u ∧ _
  rw [G,hsq]
  refine ⟨mul_le_mul_of_nonneg_right cb ?_,?_⟩
  · unfold sq3 dot3
    nlinarith only [sq_nonneg (u 0),sq_nonneg (u 1),sq_nonneg (u 2)]
  · intro off
    rw [show c=0 from actual_spin_tail_cutoff_slope_has_exact_support T (S x) T0 off,zero_smul]

#print axioms actual_smoothTransition_deriv_uniform
#print axioms actual_native_physical_weight_gradient
#print axioms actual_native_physical_cutoff_gradient_price
end
end EMClassification.Tod3.SpinEnd