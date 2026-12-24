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
theorem other_end_actual_same_coalescing_signed_sheets_give_true_transverse_test
    (h : SpaceModel →ₗ[ℝ] SpaceModel →ₗ[ℝ] ℝ) (hSym : ∀ a b, h a b = h b a)
    (x v w : SpaceModel) (κ μ : ℝ) (hκ : 0 < κ) (hμ : 0 < μ)
    (hv : h v v = 1) (hw : h w w = 1)
    (hd : 0 < h (v-w) (v-w)) (hsmall : h (v-w) (v-w) < 1)
    (f g : SpaceModel → ℝ) 
    (hF : ContDiffAt ℝ ∞ f x) (hG : ContDiffAt ℝ ∞ g x)
    (hDf : ∀ a, fderiv ℝ f x a = κ*h (-v) a)
    (hDg : ∀ a, fderiv ℝ g x a = μ*h w a) :
    ∃ u w' : SpaceModel, fderiv ℝ f x u=1 ∧ fderiv ℝ g x u=0 ∧ fderiv ℝ g x w'=1 := by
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
  obtain ⟨e₁,e₂⟩ : fderiv ℝ f x (J (1,0))=1 ∧ fderiv ℝ g x (J (1,0))=0 := by
    have h := hJ (1,0)
    rw [hA] at h
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  have e₃ : fderiv ℝ g x (J (0,1))=1 := by
    have h := hJ (0,1)
    rw [hA] at h
    exact congrArg Prod.snd h
  exact ⟨J (1,0),J (0,1),e₁,e₂,e₃⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_coalescing_signed_sheets_give_true_transverse_test
