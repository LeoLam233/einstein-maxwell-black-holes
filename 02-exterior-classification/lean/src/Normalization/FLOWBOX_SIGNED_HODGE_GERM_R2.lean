import TOD4_FIXED_CHART_STATIONARY_HODGE_R2

/-! The fixed orientation of the real Cartesian product
uses a single sign in each actual ambient germ. Its sign is
produced by the invertible Jacobian, without any DOC-level
orientation or choice of global potential. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold Topology ContDiff Matrix
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1700000

theorem norm_chart_hodge_signed_actual_matrix_germ
    (G G' K K' : FourMatrix) (J : FourMatrix)
    (Lor : G.det<0) (det : J.det≠0)
    (metric : G'=J.transpose*G*J) (tensor : K'=J.transpose*K*J) :
    let s := if 0<J.det then (1:ℝ) else -1
    (s=1∨s= -1) ∧ G'.det<0 ∧
      physicalPointDual G' K' 1=J.transpose*physicalPointDual G K s*J := by
  intro s
  have neg : G'.det<0 := by
    rw [metric,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    have eq : J.det*G.det*J.det=(J.det)^2*G.det := by ring
    rw [eq]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero det) Lor
  have sg : s=1∨s= -1 := by by_cases h : 0<J.det <;> simp [s,h]
  have pr : 0<s*1*J.det := by
    by_cases h : 0<J.det
    · simp [s,h]
    · have q : J.det<0 := lt_of_le_of_ne (le_of_not_gt h) det
      simpa [s,h] using neg_pos.mpr q
  exact ⟨sg,neg,
    physicalPointDual_covariant G G' K K' J 1 s (Or.inl rfl) sg Lor neg metric tensor (by simpa only [one_mul,mul_one] using pr)⟩

theorem norm_chart_hodge_sign_constant_of_determinant_germ
    {X : Type*} [TopologicalSpace X] (d : X→ℝ) (x : X)
    (reg : ContinuousAt d x) (notZero : d x≠0) :
    (fun y=>if 0<d y then (1:ℝ) else -1)=ᶠ[𝓝 x]
      (fun _=>if 0<d x then (1:ℝ) else -1) := by
  by_cases h : 0<d x
  · have U : ∀ᶠ y in 𝓝 x,0<d y := reg.eventually (Ioi_mem_nhds h)
    exact U.mono (fun _ a=>by simp [a,h])
  · have neg : d x<0 := lt_of_le_of_ne (le_of_not_gt h) notZero
    have U : ∀ᶠ y in 𝓝 x,d y<0 := reg.eventually (Iio_mem_nhds neg)
    exact U.mono (fun _ a=>by simp [not_lt_of_ge a.le,h])

end
end EMClassification
#print axioms EMClassification.norm_chart_hodge_signed_actual_matrix_germ
#print axioms EMClassification.norm_chart_hodge_sign_constant_of_determinant_germ

