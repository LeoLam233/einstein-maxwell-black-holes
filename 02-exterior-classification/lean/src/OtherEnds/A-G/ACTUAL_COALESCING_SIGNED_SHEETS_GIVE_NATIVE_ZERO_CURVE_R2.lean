import TOD6_OTHER_END_ACTUAL_COALESCING_TWO_NORMALS_NATIVE_RIGHT_INVERSE
import TOD6_OTHER_END_ACTUAL_JOINT_CONSTRAINT_NATIVE_KERNEL_DIM_ONE
import TOD6_OTHER_END_ACTUAL_CORNER_NONZERO_PARAMETER_VELOCITY_R2
open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Two actual signed differentials in one positive-gap, coalescing cut
have a common smooth parametrized zero curve. The first signed differential
points along -v, the second along w. The coordinates and derivatives are
of f and g themselves; no independent rank or submanifold premise is used. -/
theorem other_end_actual_same_signed_coalescing_sheets_have_a_native_immersed_zero_curve
    (h : SpaceModel →ₗ[ℝ] SpaceModel →ₗ[ℝ] ℝ) (hSym : ∀ a b, h a b = h b a)
    (x v w : SpaceModel) (κ μ : ℝ) (hκ : 0 < κ) (hμ : 0 < μ)
    (hv : h v v = 1) (hw : h w w = 1)
    (hd : 0 < h (v-w) (v-w)) (hsmall : h (v-w) (v-w) < 1)
    (f g : SpaceModel → ℝ) (hf : f x=0) (hg : g x=0)
    (hF : ContDiffAt ℝ ∞ f x) (hG : ContDiffAt ℝ ∞ g x)
    (hDf : ∀ a, fderiv ℝ f x a = κ*h (-v) a)
    (hDg : ∀ a, fderiv ℝ g x a = μ*h w a) :
    ∃ (ell : SpaceModel →L[ℝ] ℝ) (c : ℝ → SpaceModel),
      c (ell x)=x ∧ (∀ t, ell (c t)=t) ∧ ContDiffAt ℝ ∞ c (ell x) ∧
      ell (fderiv ℝ c (ell x) 1)=1 ∧ fderiv ℝ c (ell x) 1 ≠ 0 ∧
      (∀ᶠ y in 𝓝 x, (f y=0 ∧ g y=0) ↔ c (ell y)=y) ∧
      (∀ᶠ t in 𝓝 (ell x), f (c t)=0 ∧ g (c t)=0) := by
  let A := fderiv ℝ (fun y => (f y,g y)) x
  let d := Real.sqrt (h (v-w) (v-w))
  have hd' : 0 < d := Real.sqrt_pos.2 hd
  have hd2 : d^2 = h (v-w) (v-w) := Real.sq_sqrt hd.le
  have hsmall' : d < 1 := by nlinarith only [hd',hd2,hsmall]
  have hs : d^2 = 2-2*h v w := by
    rw [hd2]; simp only [map_sub,LinearMap.sub_apply,hv,hw,hSym w v]; ring
  have hA (u : SpaceModel) : A u = (fderiv ℝ f x u, fderiv ℝ g x u) := by
    change fderiv ℝ (fun y => (f y,g y)) x u = _
    rw [(((hF.differentiableAt (by simp)).hasFDerivAt).prodMk
      ((hG.differentiableAt (by simp)).hasFDerivAt)).fderiv]
    rfl
  have hAv : A v = (-κ,μ*h v w) := by
    rw [hA,hDf,hDg,map_neg,LinearMap.neg_apply,hv,hSym w v]; simp
  have hAw : A w = ((-κ)*h v w,μ) := by
    rw [hA,hDf,hDg,map_neg,LinearMap.neg_apply,hw]; simp
  obtain ⟨J,hJ,_⟩ := other_end_actual_coalescing_two_normals_produce_native_right_inverse
    A v w (h v w) d (-κ) μ hd' hsmall' hs (neg_ne_zero.mpr hκ.ne') hμ.ne' hAv hAw
  obtain ⟨ell,c,hx,hL,hC,hEq⟩ := other_end_actual_native_corner_has_real_parameter_and_readback
    f g x hf hg hF hG J hJ (other_end_actual_joint_constraint_native_kernel_dimension_one A J hJ)
  obtain ⟨hV,hN⟩ := other_end_actual_real_corner_has_nonzero_readback_velocity ell c (ell x) hC hL
  have hT : Tendsto c (𝓝 (ell x)) (𝓝 x) := by
    simpa only [hx] using hC.continuousAt.tendsto
  exact ⟨ell,c,hx,hL,hC,hV,hN,hEq,(hT.eventually hEq).mono (fun t ht => ht.mpr (by rw [hL t]))⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_signed_coalescing_sheets_have_a_native_immersed_zero_curve
